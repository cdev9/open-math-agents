import OMAStatements.S_mo_434018
import Mathlib

open ArithmeticFunction

namespace OMA.Aux434018

lemma part1 (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (R := ℤ) ArithmeticFunction.moebius N
  rw [ArithmeticFunction.moebius_mul_coe_zeta] at h
  rw [hI, ← h]
  simp only [ArithmeticFunction.one_apply]
  rw [Finset.sum_ite_eq']
  simp
  omega

lemma part2 (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ 1 := by
  have h1 : (∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ)) = 1 := by
    have h0 := congrArg (fun z : ℤ => (z : ℝ)) (part1 N hN)
    push_cast at h0
    exact h0
  have hsum : (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ)) - 1 =
      ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, ← h1, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hbound : |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| ≤
      ∑ n ∈ Finset.Icc 1 N, (1 - if n = 1 then (1 : ℝ) else 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hμ : |((moebius n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    have hθ0 : 0 ≤ (N : ℝ) / n - ((N / n : ℕ) : ℝ) := sub_nonneg.mpr Nat.cast_div_le
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hθ1 : (N : ℝ) / n - ((N / n : ℕ) : ℝ) ≤ 1 := by
      have h2 := Nat.lt_mul_div_succ N (show 0 < n by omega)
      have h3 : (N : ℝ) < n * (((N / n : ℕ) : ℝ) + 1) := by exact_mod_cast h2
      rw [sub_le_iff_le_add, div_le_iff₀ hnpos]
      nlinarith
    rw [abs_mul, abs_of_nonneg hθ0]
    by_cases hone : n = 1
    · subst hone
      simp
    · rw [if_neg hone, sub_zero]
      calc |((moebius n : ℤ) : ℝ)| * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) ≤ 1 * 1 :=
            mul_le_mul hμ hθ1 hθ0 (by norm_num)
        _ = 1 := by norm_num
  have hcount : ∑ n ∈ Finset.Icc 1 N, (1 - if n = 1 then (1 : ℝ) else 0) = (N : ℝ) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq']
    simp [hN]
  rw [← hsum, hcount] at hbound
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp hbound
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hNpos
    linarith
  · apply le_of_mul_le_mul_left _ hNpos
    linarith

end OMA.Aux434018

theorem OMA.solution : type_of% @OMA.S_mo_434018.main :=
  fun N hN => ⟨OMA.Aux434018.part1 N hN, OMA.Aux434018.part2 N hN⟩
