import OMAStatements.S_mo_220105
import Mathlib

namespace OMA.Aux220105

lemma floor_root (x : ℝ) (k m : ℕ) (hk : k ≠ 0) (h1 : (m : ℝ) ^ k ≤ x)
    (h2 : x < ((m : ℝ) + 1) ^ k) : ⌊x ^ ((1 : ℝ) / (k : ℝ))⌋₊ = m := by
  have hx : 0 ≤ x := le_trans (by positivity) h1
  have hk' : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
  rw [Nat.floor_eq_iff (Real.rpow_nonneg hx _)]
  constructor
  · calc (m : ℝ) = ((m : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg m) hk]
      _ ≤ x ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_le_rpow (by positivity) h1 hk'.le
  · calc x ^ ((1 : ℝ) / (k : ℝ)) < (((m : ℝ) + 1) ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.rpow_lt_rpow hx h2 hk'
      _ = (m : ℝ) + 1 := by
          rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hk]

end OMA.Aux220105

theorem OMA.solution : type_of% @OMA.S_mo_220105.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_220105.meanPrimeFactor
    have hl : (Nat.primeFactorsList 6500).length = 6 := by simp
    rw [Nat.prod_primeFactorsList (by norm_num), hl]
    exact OMA.Aux220105.floor_root _ 6 4 (by norm_num) (by norm_num) (by norm_num)
  · intro p hp
    unfold OMA.S_mo_220105.meanPrimeFactor
    rw [Nat.prod_primeFactorsList hp.ne_zero, Nat.primeFactorsList_prime hp]
    exact OMA.Aux220105.floor_root _ 1 p one_ne_zero (by simp) (by simp)
  · intro p k hp hk
    unfold OMA.S_mo_220105.meanPrimeFactor
    rw [Nat.prod_primeFactorsList (pow_ne_zero k hp.ne_zero), hp.primeFactorsList_pow,
      List.length_replicate]
    apply OMA.Aux220105.floor_root _ k p (by omega)
    · push_cast
      exact le_rfl
    · push_cast
      exact pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
  · intro n hn
    unfold OMA.S_mo_220105.meanPrimeFactor
    rw [Nat.prod_primeFactorsList (by omega), ArithmeticFunction.cardFactors_apply]
