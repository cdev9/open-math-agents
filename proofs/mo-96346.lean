import OMAStatements.S_mo_96346
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_96346.main := by
  intro C D _ _ r l _ _ adj G _
  have hr : PreservesLimitsOfSize.{0, 0} r := adj.rightAdjoint_preservesLimits
  refine ⟨?_, ?_⟩
  · intro hiso
    have hiso' : ∀ X : C, IsIso (adj.unit.app (G.obj (r.obj X))) := hiso
    let e : r ⋙ G ≅ ((r ⋙ G) ⋙ l) ⋙ r :=
      NatIso.ofComponents (fun X => asIso (adj.unit.app (G.obj (r.obj X)))) (by
        intro X Y f
        simp)
    have h1 : PreservesFiniteLimits (r ⋙ G) := inferInstance
    have h2 : PreservesFiniteLimits (((r ⋙ G) ⋙ l) ⋙ r) := preservesFiniteLimits_of_natIso e
    exact preservesFiniteLimits_of_reflects_of_preserves ((r ⋙ G) ⋙ l) r
  · intro hl
    infer_instance
