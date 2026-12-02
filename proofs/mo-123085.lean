import OMAStatements.S_mo_123085
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_123085.main := by
  intro n S R d hd hS hR l u
  have hne : ∀ i, d i ≠ 0 := fun i => (hd i).ne'
  have key : ∀ i, (R *ᵥ (diagonal d *ᵥ u)) i = (S *ᵥ u) i / d i := by
    intro i
    simp only [mulVec, dotProduct, diagonal_apply]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [hR]
    simp
    have := hne i
    have := hne j
    field_simp
  constructor
  · intro h
    funext i
    have h1 := congrFun h i
    rw [key i] at h1
    simp only [Pi.smul_apply, mulVec_diagonal, smul_eq_mul] at h1 ⊢
    have := hne i
    field_simp at h1
    linarith
  · intro h
    funext i
    have h1 := congrFun h i
    rw [key i]
    simp only [Pi.smul_apply, mulVec_diagonal, smul_eq_mul] at h1 ⊢
    have := hne i
    rw [h1]
    field_simp
