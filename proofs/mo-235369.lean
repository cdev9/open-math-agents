import OMAStatements.S_mo_235369
import Mathlib

namespace OMA.Aux235369

open OMA.S_mo_235369

lemma H_zero (z : ℝ) : H 0 z = 1 := rfl
lemma H_one (z : ℝ) : H 1 z = 2 * z := rfl
lemma H_ss (k : ℕ) (z : ℝ) :
    H (k + 2) z = 2 * z * H (k + 1) z - 2 * ((k : ℝ) + 1) * H k z := rfl

end OMA.Aux235369

theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by
  intro n x y hxy
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  induction n with
  | zero =>
    have e2x : OMA.S_mo_235369.H (0 + 2) x = 2 * x * (2 * x) - 2 * (((0 : ℕ) : ℝ) + 1) * 1 := rfl
    have e2y : OMA.S_mo_235369.H (0 + 2) y = 2 * y * (2 * y) - 2 * (((0 : ℕ) : ℝ) + 1) * 1 := rfl
    have e1x : OMA.S_mo_235369.H (0 + 1) x = 2 * x := rfl
    have e1y : OMA.S_mo_235369.H (0 + 1) y = 2 * y := rfl
    have e0y : OMA.S_mo_235369.H 0 y = 1 := rfl
    rw [Finset.sum_range_one, e2x, e2y, e1x, e1y, e0y]
    simp only [Nat.factorial, Nat.cast_zero, Nat.cast_one, zero_add, pow_zero, mul_one]
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have e3x : OMA.S_mo_235369.H (n + 1 + 2) x = 2 * x * OMA.S_mo_235369.H (n + 1 + 1) x
        - 2 * (((n + 1 : ℕ) : ℝ) + 1) * OMA.S_mo_235369.H (n + 1) x := rfl
    have e3y : OMA.S_mo_235369.H (n + 1 + 2) y = 2 * y * OMA.S_mo_235369.H (n + 1 + 1) y
        - 2 * (((n + 1 : ℕ) : ℝ) + 1) * OMA.S_mo_235369.H (n + 1) y := rfl
    have e2x : OMA.S_mo_235369.H (n + 1 + 1) x = 2 * x * OMA.S_mo_235369.H (n + 1) x
        - 2 * ((n : ℝ) + 1) * OMA.S_mo_235369.H n x := rfl
    have e2y : OMA.S_mo_235369.H (n + 1 + 1) y = 2 * y * OMA.S_mo_235369.H (n + 1) y
        - 2 * ((n : ℝ) + 1) * OMA.S_mo_235369.H n y := rfl
    have e2x' : OMA.S_mo_235369.H (n + 2) x = 2 * x * OMA.S_mo_235369.H (n + 1) x
        - 2 * ((n : ℝ) + 1) * OMA.S_mo_235369.H n x := rfl
    have e2y' : OMA.S_mo_235369.H (n + 2) y = 2 * y * OMA.S_mo_235369.H (n + 1) y
        - 2 * ((n : ℝ) + 1) * OMA.S_mo_235369.H n y := rfl
    simp only [e3x, e3y, e2x, e2y, e2x', e2y']
    have hf1 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ (n + 1)]
    push_cast
    field_simp
    ring
