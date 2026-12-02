import OMAStatements.S_mo_434486
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434486.main := by
  intro f hf hf' h
  exact convexOn_univ_of_deriv2_nonneg hf hf' h
