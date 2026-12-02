import OMAStatements.S_mo_134131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134131.main := by
  intro x y h hx
  have hs : (1 + x) ≠ 0 := by
    intro h0
    apply hx
    linarith
  have key : (y / (1 + x)) ^ 2 = (1 - x) / (1 + x) := by
    rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hs) hs]
    linear_combination (1 + x) * h
  have e1 : (1 : ℚ) + (1 - x) / (1 + x) = 2 / (1 + x) := by
    field_simp
    ring
  have e2 : (1 : ℚ) - (1 - x) / (1 + x) = 2 * x / (1 + x) := by
    field_simp
    ring
  refine ⟨y / (1 + x), ?_, ?_⟩
  · rw [key, e1, e2]
    field_simp
  · rw [key, e1]
    field_simp
