import OMAStatements.S_mo_230176
import Mathlib

namespace OMA.Aux230176

theorem exists_equiv (V : Type) [AddCommGroup V] [Module ℚ V]
    (hV : Cardinal.mk V = Cardinal.continuum) :
    ∃ f : ℝ ≃ V, ∀ x y : ℝ, f (x + y) = f x + f y := by
  have hne : Nonempty (ℝ ≃ₗ[ℚ] V) := by
    apply nonempty_linearEquiv_of_rank_eq
    rw [Real.rank_rat_real]
    have h := Module.Free.rank_eq_mk_of_infinite_lt ℚ V (by
      simpa [hV] using Cardinal.aleph0_lt_continuum)
    rw [h, hV]
  obtain ⟨e⟩ := hne
  exact ⟨e.toEquiv, fun x y => e.map_add x y⟩

end OMA.Aux230176

theorem OMA.solution : type_of% @OMA.S_mo_230176.main := by
  intro U
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨Equiv.addCommGroup f.symm, ?_, ⟨Equiv.module ℚ f.symm⟩⟩
    intro x y
    show f (f.symm x + f.symm y) = U x y
    rw [hf, f.apply_symm_apply, f.apply_symm_apply]
  · rintro ⟨G, hadd, ⟨mod⟩⟩
    obtain ⟨f, hf⟩ := @OMA.Aux230176.exists_equiv ℝ G mod Cardinal.mk_real
    exact ⟨f, fun x y => (hf x y).trans (hadd (f x) (f y))⟩
