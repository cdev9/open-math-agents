import OMAStatements.S_mo_76496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76496.main := by
  exact ⟨Filter.hyperfilter ℕ, Filter.hyperfilter_le_cofinite⟩
