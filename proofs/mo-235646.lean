import OMAStatements.S_mo_235646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235646.main := by
  have hS : ∀ y : ZMod 2 × ZMod 2, ∃ x : ZMod 2 × ZMod 4,
      OMA.S_mo_235646.reduceSecond x = y := by decide
  have hK : ∀ x : ZMod 2 × ZMod 4, OMA.S_mo_235646.reduceSecond x = 0 →
      ∃ z : ZMod 2 × ZMod 4, x = z + z := by decide
  have h2 : ∀ w : ZMod 2 × ZMod 2, w + w = 0 := by decide
  have hN : ∀ y : ZMod 2 × ZMod 4, y + y = 0 →
      OMA.S_mo_235646.reduceSecond y ≠ (OMA.S_mo_235646.reduceSecond (1, 0)).swap := by decide
  refine ⟨?_, hS, ?_, ?_⟩
  · intro A B _ _ ψ
    exact ⟨MulEquiv.prodCongr (MulEquiv.refl A) ψ, fun x => rfl⟩
  · rw [AddSubgroup.characteristic_iff_le_comap]
    intro φ x hx
    rw [AddMonoidHom.mem_ker] at hx
    obtain ⟨z, rfl⟩ := hK x hx
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_ker]
    show OMA.S_mo_235646.reduceSecond (φ (z + z)) = 0
    rw [map_add, map_add]
    exact h2 _
  · rintro ⟨φ, hφ⟩
    have h1 := hφ (1, 0)
    have h3 : φ (1, 0) + φ (1, 0) = 0 := by
      rw [← map_add]
      have h4 : ((1, 0) : ZMod 2 × ZMod 4) + (1, 0) = 0 := by decide
      rw [h4, map_zero]
    exact hN _ h3 h1
