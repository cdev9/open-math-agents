import OMAStatements.S_mo_208392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208392.main := by
  intro n A
  constructor
  · apply Matrix.det_eq_prod_roots_charpoly
  · apply Matrix.trace_eq_sum_roots_charpoly
