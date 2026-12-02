import OMAStatements.S_mo_368001
import Mathlib

namespace OMA.Aux368001

lemma rel_all {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) (ρ : FreeGroup (Fin n) →* (ℝ ≃o ℝ))
    (h : ℝ ≃o ℝ)
    (hgen : ∀ i : Fin n, h * ρ (FreeGroup.of i) * h⁻¹ = ρ (φ (FreeGroup.of i))) :
    ∀ g : FreeGroup (Fin n), ρ (φ g) = h * ρ g * h⁻¹ := by
  have heq : ρ.comp φ.toMonoidHom = (MulAut.conj h).toMonoidHom.comp ρ := by
    apply FreeGroup.ext_hom
    intro i
    show ρ (φ (FreeGroup.of i)) = h * ρ (FreeGroup.of i) * h⁻¹
    exact (hgen i).symm
  intro g
  exact DFunLike.congr_fun heq g

lemma rel_zpow {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) (ρ : FreeGroup (Fin n) →* (ℝ ≃o ℝ))
    (h : ℝ ≃o ℝ) (hall : ∀ g : FreeGroup (Fin n), ρ (φ g) = h * ρ g * h⁻¹) :
    ∀ (k : ℤ) (g : FreeGroup (Fin n)), ρ ((φ ^ k) g) = h ^ k * ρ g * (h ^ k)⁻¹ := by
  have hinv : ∀ g, ρ (φ⁻¹ g) = h⁻¹ * ρ g * h := by
    intro g
    have h1 := hall (φ⁻¹ g)
    rw [MulAut.apply_inv_self] at h1
    rw [h1]
    group
  intro k
  refine Int.induction_on k ?_ ?_ ?_
  · intro g
    simp
  · intro i ih g
    rw [zpow_add_one, zpow_add_one, MulAut.mul_apply, ih, hall]
    group
  · intro i ih g
    rw [zpow_sub_one, zpow_sub_one, MulAut.mul_apply, ih, hinv]
    group

end OMA.Aux368001

theorem OMA.solution : type_of% @OMA.S_mo_368001.main := by
  intro n φ ρ _
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨σ (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))), ?_⟩
    intro i
    simp only [MonoidHom.comp_apply]
    have h1 := SemidirectProduct.inl_aut (φ := OMA.S_mo_368001.cyclicAction φ)
      (Multiplicative.ofAdd (1 : ℤ)) (FreeGroup.of i)
    have h2 : OMA.S_mo_368001.cyclicAction φ (Multiplicative.ofAdd (1 : ℤ)) = φ := by
      simp [OMA.S_mo_368001.cyclicAction]
    rw [h2] at h1
    rw [h1, map_mul, map_mul, map_inv, map_inv]
  · rintro ⟨h, hgen⟩
    have hall := OMA.Aux368001.rel_all φ ρ h hgen
    have hz := OMA.Aux368001.rel_zpow φ ρ h hall
    refine ⟨SemidirectProduct.lift ρ (zpowersHom _ h) ?_, SemidirectProduct.lift_comp_inl _ _ _⟩
    intro z
    apply MonoidHom.ext
    intro g
    exact hz (Multiplicative.toAdd z) g
