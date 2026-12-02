import OMAStatements.S_mo_202645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202645.main := by
  intro x hx
  have hxq : (x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx
  rw [padicNorm.eq_zpow_of_nonzero hxq, padicValRat.of_int, not_lt]
  have hdvd : ((2 : ℕ) : ℤ) ^ padicValInt 2 x ∣ x := padicValInt_dvd x
  have hle : ((2 : ℕ) : ℤ) ^ padicValInt 2 x ≤ |x| :=
    Int.le_of_dvd (abs_pos.mpr hx) ((dvd_abs _ _).mpr hdvd)
  have hle' : ((2 : ℕ) : ℚ) ^ padicValInt 2 x ≤ |(x : ℚ)| := by exact_mod_cast hle
  have hpos : (0 : ℚ) < ((2 : ℕ) : ℚ) ^ padicValInt 2 x := by positivity
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith
