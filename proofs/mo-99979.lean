import OMAStatements.S_mo_99979
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99979.main := by
  refine ⟨fun s x => ((Polynomial.bernoulli ⌊s⌋₊).map (algebraMap ℚ ℝ)).eval x, ?_, ?_⟩
  · intro n x
    simp
  · intro s
    exact ⟨(Polynomial.bernoulli ⌊s⌋₊).map (algebraMap ℚ ℝ), fun x => rfl⟩
