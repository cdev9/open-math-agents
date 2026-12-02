import OMAStatements.S_mo_504932
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_504932.main := by
  intro C _ D _ F h
  constructor
  · have hG : ∀ X : Cᵒᵖ, (coyoneda : Dᵒᵖ ⥤ D ⥤ Type _).essImage (F.obj X) := by
      intro X
      obtain ⟨Y, hY⟩ := h X
      exact ⟨Opposite.op Y, hY⟩
    refine ⟨(Functor.essImage.liftFunctor F coyoneda hG).unop, ⟨?_⟩⟩
    exact (Functor.isoWhiskerRight (Functor.unopOpIso _) coyoneda) ≪≫
      Functor.essImage.liftFunctorCompIso F coyoneda hG
  · rintro G G' ⟨e⟩ ⟨e'⟩
    exact ⟨(NatIso.removeOp (Functor.fullyFaithfulCancelRight coyoneda (e ≪≫ e'.symm))).symm⟩
