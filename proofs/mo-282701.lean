import OMAStatements.S_mo_282701
import Mathlib

namespace OMA.Aux282701

theorem minor_zero {n m : ℕ} (U : Set (OMA.S_mo_282701.CSpace n))
    (F : OMA.S_mo_282701.CSpace n → OMA.S_mo_282701.CSpace m) (y : OMA.S_mo_282701.CSpace n)
    (hy : y ∈ OMA.S_mo_282701.critical n m U F) (rows : Fin n ↪ Fin m) :
    OMA.S_mo_282701.minor F rows y = 0 := by
  obtain ⟨hyU, hyn⟩ := hy
  unfold OMA.S_mo_282701.minor
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hker
  apply hyn
  have hinj : Function.Injective
      ((LinearMap.funLeft ℂ ℂ rows).comp (fderiv ℂ F y).toLinearMap) :=
    LinearMap.ker_eq_bot.mp hker
  intro a b hab
  apply hinj
  exact congrArg (LinearMap.funLeft ℂ ℂ rows) hab

end OMA.Aux282701

theorem OMA.solution : type_of% @OMA.S_mo_282701.main := by
  intro n m U F hnm hU hF h
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨x, hx⟩
  obtain ⟨rows, D, hD⟩ := h x hx
  have hsrc := hD.mem_toOpenPartialHomeomorph_source
  have hopen := (hD.toOpenPartialHomeomorph _).open_source
  have hinj := (hD.toOpenPartialHomeomorph _).injOn
  have heq : ({⟨x, hx⟩} : Set (OMA.S_mo_282701.critical n m U F)) =
      Subtype.val ⁻¹' (hD.toOpenPartialHomeomorph _).source := by
    ext ⟨y, hy⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Subtype.mk.injEq]
    constructor
    · intro hyx
      rw [hyx]
      exact hsrc
    · intro hys
      apply hinj hys hsrc
      change (fun y i => OMA.S_mo_282701.minor F (rows i) y) y =
        (fun y i => OMA.S_mo_282701.minor F (rows i) y) x
      funext i
      change OMA.S_mo_282701.minor F (rows i) y = OMA.S_mo_282701.minor F (rows i) x
      rw [OMA.Aux282701.minor_zero U F y hy, OMA.Aux282701.minor_zero U F x hx]
  rw [heq]
  exact hopen.preimage continuous_subtype_val
