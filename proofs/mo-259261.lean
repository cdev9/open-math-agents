import OMAStatements.S_mo_259261
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_259261.main := by
  intro C _ T
  refine ⟨?_, ?_⟩
  · intro h
    have h2 : (T.free ⋙ T.forget).IsRightAdjoint := inferInstance
    exact h2
  · intro hc h
    have h2 : (T.free ⋙ T.forget).IsRightAdjoint := h
    exact isRightAdjoint_triangle_lift_monadic T.forget
