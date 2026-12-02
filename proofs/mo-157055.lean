import OMAStatements.S_mo_157055
import Mathlib

namespace OMA.Aux157055

universe u

theorem no (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (h : ∀ (d : ℕ), ringKrullDim R = d →
      OMA.S_mo_157055.GeneralizedCohenMacaulay R (ModuleCat.of R R) →
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M],
        OMA.S_mo_157055.MaximalGeneralizedCohenMacaulay R M →
        ∀ N : ModuleCat.{u} R, OMA.S_mo_157055.IsSyzygy R d M N →
          OMA.S_mo_157055.MaximalGeneralizedCohenMacaulay R N) : False := by
  have hdim1 : ringKrullDim R = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one R
  have hdim : ringKrullDim R = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [hdim1, Nat.cast_one]
  have hsd : Module.supportDim R (ModuleCat.of R R) = ringKrullDim R :=
    Module.supportDim_self_eq_ringKrullDim R
  have hNoeth : IsNoetherian R (ModuleCat.of R R) := (inferInstance : IsNoetherian R R)
  have hFin : Module.Finite R (ModuleCat.of R R) := (inferInstance : Module.Finite R R)
  have hG : OMA.S_mo_157055.GeneralizedCohenMacaulay R (ModuleCat.of R R) := by
    intro i hi
    rw [hsd, hdim1] at hi
    have hi0 : i = 0 := by
      by_contra hne
      have h1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hne
      have h2 : ((1 : ℕ) : WithBot ℕ∞) ≤ (i : WithBot ℕ∞) := Nat.mono_cast h1
      have h3 := lt_of_le_of_lt h2 hi
      simp at h3
    subst hi0
    show IsNoetherian R ((IsLocalRing.maximalIdeal R).primaryComponent (ModuleCat.of R R))
    infer_instance
  have hM : OMA.S_mo_157055.MaximalGeneralizedCohenMacaulay R (ModuleCat.of R R) := ⟨hsd, hG⟩
  have hker : LinearMap.ker (LinearMap.id : (ModuleCat.of R R) →ₗ[R] (ModuleCat.of R R)) = ⊥ :=
    LinearMap.ker_id
  have hsyz : OMA.S_mo_157055.IsSyzygy R 1 (ModuleCat.of R R)
      (ModuleCat.of R
        (LinearMap.ker (LinearMap.id : (ModuleCat.of R R) →ₗ[R] (ModuleCat.of R R)))) := by
    show ∃ (F : ModuleCat.{u} R), Module.Free R F ∧ Module.Finite R F ∧
      ∃ f : F →ₗ[R] (ModuleCat.of R R), Function.Surjective f ∧
        LinearMap.ker f ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R F) ∧
        OMA.S_mo_157055.IsSyzygy R 0 (ModuleCat.of R (LinearMap.ker f))
          (ModuleCat.of R
            (LinearMap.ker (LinearMap.id : (ModuleCat.of R R) →ₗ[R] (ModuleCat.of R R))))
    refine ⟨ModuleCat.of R R, (inferInstance : Module.Free R R),
      (inferInstance : Module.Finite R R), LinearMap.id, Function.surjective_id, ?_, ?_⟩
    · rw [hker]
      exact bot_le
    · show Nonempty (_ ≃ₗ[R] _)
      exact ⟨LinearEquiv.refl R _⟩
  have hN := h 1 hdim hG (ModuleCat.of R R) hM _ hsyz
  have h1 := hN.1
  have hsub : Subsingleton
      (LinearMap.ker (LinearMap.id : (ModuleCat.of R R) →ₗ[R] (ModuleCat.of R R))) := by
    rw [hker]
    infer_instance
  have h2 : Module.supportDim R (ModuleCat.of R
      (LinearMap.ker (LinearMap.id : (ModuleCat.of R R) →ₗ[R] (ModuleCat.of R R)))) = ⊥ :=
    Module.supportDim_eq_bot_of_subsingleton R _
  rw [h2, hdim1] at h1
  simp at h1

end OMA.Aux157055

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157055.main) := by
  intro h
  exact OMA.Aux157055.no (PowerSeries (ULift ℚ)) (fun d => h (PowerSeries (ULift ℚ)) d)
