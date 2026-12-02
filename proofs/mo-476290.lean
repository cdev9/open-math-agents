import OMAStatements.S_mo_476290
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_476290.main := by
  intro C _ D _ F
  constructor
  · constructor
    · rintro ⟨G, ⟨adj⟩⟩
      exact (adj.toEquivalence).isEquivalence_inverse
    · intro hF
      exact ⟨F.inv, ⟨F.asEquivalence.symm.toAdjunction⟩⟩
  · constructor
    · rintro ⟨G, ⟨adj⟩⟩
      exact (adj.toEquivalence).isEquivalence_functor
    · intro hF
      exact ⟨F.inv, ⟨F.asEquivalence.toAdjunction⟩⟩
