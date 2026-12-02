import OMAStatements.S_mo_504267
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_504267.main := by
  constructor
  · refine (Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 1)
      (by norm_num) (by norm_num)).mono ?_
    rintro p ⟨hp, hmod⟩
    refine ⟨hp, ?_⟩
    haveI : Fact p.Prime := ⟨hp⟩
    have h4 : p % 4 ≠ 3 := by
      have h := hmod
      unfold Nat.ModEq at h
      omega
    obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr h4
    intro hirr
    have hC : (C r : (ZMod p)[X]) * C r = -1 := by
      rw [← C_mul, ← hr]
      simp
    have hfac : (X ^ 2 + 1 : (ZMod p)[X]) = (X - C r) * (X - C (-r)) := by
      rw [C_neg]
      linear_combination hC
    rw [hfac] at hirr
    rcases hirr.isUnit_or_isUnit rfl with h | h
    · exact not_isUnit_X_sub_C r h
    · exact not_isUnit_X_sub_C (-r) h
  · refine (Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3)
      (by norm_num) (by norm_num)).mono ?_
    rintro p ⟨hp, hmod⟩
    refine ⟨hp, ?_⟩
    haveI : Fact p.Prime := ⟨hp⟩
    have h4 : p % 4 = 3 := by
      have h := hmod
      unfold Nat.ModEq at h
      omega
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have hd : (X ^ 2 + 1 : (ZMod p)[X]).natDegree = 2 := by
        rw [← C_1, natDegree_X_pow_add_C]
      rw [hd]
      decide
    · intro x hx
      have hx' : x ^ 2 + 1 = 0 := by simpa [IsRoot] using hx
      have hsq : IsSquare (-1 : ZMod p) := ⟨x, by linear_combination -hx'⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) h4
