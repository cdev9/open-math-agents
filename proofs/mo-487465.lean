import OMAStatements.S_mo_487465
import Mathlib

open Polynomial

namespace OMA.Aux487465

lemma alt_sq (d : ℕ) (hd : Odd d) :
    ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * ((d.choose i : ℤ)) ^ 2 = 0 := by
  have h : ∑ j ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ (d + 1 - 1 - j) * ((d.choose (d + 1 - 1 - j) : ℤ)) ^ 2
      = ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * ((d.choose j : ℤ)) ^ 2 :=
    Finset.sum_range_reflect (fun i => (-1 : ℤ) ^ i * ((d.choose i : ℤ)) ^ 2) (d + 1)
  have h2 : ∑ j ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ (d + 1 - 1 - j) * ((d.choose (d + 1 - 1 - j) : ℤ)) ^ 2
      = - ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * ((d.choose j : ℤ)) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj' : j ≤ d := by
      have hj2 := Finset.mem_range.mp hj
      omega
    have e1 : d + 1 - 1 - j = d - j := by omega
    rw [e1, Nat.choose_symm hj']
    have h3 : (-1 : ℤ) ^ (d - j) * (-1) ^ j = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hj', hd.neg_one_pow]
    have h4 : (-1 : ℤ) ^ j * (-1) ^ j = 1 := by
      rw [← mul_pow]
      simp
    have e2 : (-1 : ℤ) ^ (d - j) = -(-1) ^ j := by
      calc (-1 : ℤ) ^ (d - j) = (-1) ^ (d - j) * ((-1) ^ j * (-1) ^ j) := by rw [h4, mul_one]
        _ = ((-1) ^ (d - j) * (-1) ^ j) * (-1) ^ j := by ring
        _ = -(-1) ^ j := by
          rw [h3]
          ring
    rw [e2]
    ring
  rw [h2] at h
  linarith

lemma eval_P0 {R : Type} [CommRing R] (y₁ y₂ : R) (d : ℕ) (hd : Odd d) :
    (OMA.S_mo_487465.P 0 d y₁ y₂).eval (-y₂) = 0 := by
  have hP : (OMA.S_mo_487465.P 0 d y₁ y₂).eval (-y₂)
      = ∑ i ∈ Finset.range (d + 1),
        y₂ ^ d * (((-1 : ℤ) ^ i * ((d.choose i : ℤ)) ^ 2 : ℤ) : R) := by
    unfold OMA.S_mo_487465.P
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : i ≤ d := by
      have hi2 := Finset.mem_range.mp hi
      omega
    have hy : y₂ ^ d = y₂ ^ (d - i) * y₂ ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    rw [hy]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Nat.choose_zero_right, Nat.sub_zero, pow_zero, mul_one]
    push_cast
    ring
  rw [hP, ← Finset.mul_sum, ← Int.cast_sum, alt_sq d hd, Int.cast_zero, mul_zero]

lemma eval_Pd {R : Type} [CommRing R] (y₁ y₂ : R) (d : ℕ) (hd : Odd d) :
    (OMA.S_mo_487465.P d 0 y₁ y₂).eval (-y₁) = 0 := by
  have hP : (OMA.S_mo_487465.P d 0 y₁ y₂).eval (-y₁)
      = ∑ i ∈ Finset.range (d + 1),
        y₁ ^ d * (((-1 : ℤ) ^ i * ((d.choose i : ℤ)) ^ 2 : ℤ) : R) := by
    unfold OMA.S_mo_487465.P
    simp only [zero_add, add_zero, Finset.range_one, Finset.sum_singleton,
      Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : i ≤ d := by
      have hi2 := Finset.mem_range.mp hi
      omega
    have hy : y₁ ^ d = y₁ ^ (d - i) * y₁ ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    rw [hy]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Nat.choose_zero_right, Nat.sub_zero, pow_zero, mul_one]
    push_cast
    ring
  rw [hP, ← Finset.mul_sum, ← Int.cast_sum, alt_sq d hd, Int.cast_zero, mul_zero]

end OMA.Aux487465

theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by
  intro R _ y₁ y₂ d hd
  constructor
  · have h : (Polynomial.X + Polynomial.C y₂ : Polynomial R)
        = Polynomial.X - Polynomial.C (-y₂) := by
      rw [map_neg, sub_neg_eq_add]
    rw [h, Polynomial.dvd_iff_isRoot]
    exact OMA.Aux487465.eval_P0 y₁ y₂ d hd
  · have h : (Polynomial.X + Polynomial.C y₁ : Polynomial R)
        = Polynomial.X - Polynomial.C (-y₁) := by
      rw [map_neg, sub_neg_eq_add]
    rw [h, Polynomial.dvd_iff_isRoot]
    exact OMA.Aux487465.eval_Pd y₁ y₂ d hd
