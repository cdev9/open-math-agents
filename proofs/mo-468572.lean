import OMAStatements.S_mo_468572
import Mathlib

open WeakDual in
theorem OMA.solution : type_of% @OMA.S_mo_468572.main := by
  intro A _ _ _
  constructor
  · intro x z
    constructor
    · intro hz
      obtain ⟨f, hf⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz
      exact ⟨WeakDual.CharacterSpace.toAlgHom f, hf⟩
    · rintro ⟨φ, rfl⟩
      exact AlgHom.apply_mem_spectrum φ x
  · intro I
    constructor
    · intro hI
      have hker : RingHom.ker (I.toCharacterSpace) = I := by
        refine (hI.eq_of_le (WeakDual.ker_isMaximal _).ne_top ?_).symm
        intro a ha
        rw [RingHom.mem_ker]
        exact Ideal.toCharacterSpace_apply_eq_zero_of_mem I ha
      refine ⟨I.toCharacterSpace, hker, ?_⟩
      intro ψ hψ
      exact WeakDual.CharacterSpace.ext_ker (hψ.trans hker.symm)
    · rintro ⟨φ, rfl, -⟩
      exact WeakDual.ker_isMaximal φ
