import OMAStatements.S_mo_441614
import Mathlib

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_441614.main := by
  intro C _
  refine ⟨@functor_category_isIdempotentComplete _ _ _ _ ?_, inferInstance⟩
  exact (isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).mpr
    (fun _ _ _ => inferInstance)
