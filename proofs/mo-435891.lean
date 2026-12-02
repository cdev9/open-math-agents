import OMAStatements.S_mo_435891
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · ext n
    cases n with
    | zero =>
      rw [coeff_zero_X_mul, map_sub, coeff_mk, coeff_one, if_pos rfl]
      simp
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul, coeff_mk, map_sub, coeff_mk,
        coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
      push_cast
      ring
  · ext n
    have e : (2 : PowerSeries ℚ) * X * rescale (4 : ℚ) (PowerSeries.mk fun n => (2 : ℚ) ^ (n ^ 2))
        = X * (C (2 : ℚ) * rescale (4 : ℚ) (PowerSeries.mk fun n => (2 : ℚ) ^ (n ^ 2))) := by
      rw [show (C (2 : ℚ) : PowerSeries ℚ) = 2 from map_ofNat C 2]
      ring
    rw [e]
    cases n with
    | zero =>
      rw [coeff_zero_X_mul, map_sub, coeff_mk, coeff_one, if_pos rfl]
      simp
    | succ n =>
      rw [coeff_succ_X_mul, coeff_C_mul, coeff_rescale, coeff_mk, map_sub, coeff_mk, coeff_one,
        if_neg (Nat.succ_ne_zero n), sub_zero]
      have h4 : (4 : ℚ) = 2 ^ 2 := by norm_num
      have hsq : (n + 1) ^ 2 = 1 + 2 * n + n ^ 2 := by ring
      rw [h4, hsq, pow_add, pow_add, pow_one, pow_mul]
      ring
