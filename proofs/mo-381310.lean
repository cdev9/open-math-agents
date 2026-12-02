import OMAStatements.S_mo_381310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381310.main := by
  intro f g
  ext x
  simp only [Set.mem_setOf_eq, OMA.S_mo_381310.detector]
  rw [Complex.ofReal_eq_zero,
    add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _),
    Complex.normSq_eq_zero, Complex.normSq_eq_zero]
