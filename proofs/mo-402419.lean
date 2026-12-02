import OMAStatements.S_mo_402419
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402419.main := by
  intro A _ φ hφ
  constructor
  · intro h a
    have h2 : ((⟨a, 1⟩ : A ⋊[φ] Multiplicative (ZMod 2)) * ⟨1, Multiplicative.ofAdd 1⟩).left
        = ((⟨1, Multiplicative.ofAdd 1⟩ : A ⋊[φ] Multiplicative (ZMod 2)) * ⟨a, 1⟩).left := by
      rw [h]
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left] at h2
    have h3 : a = a⁻¹ := by simpa [hφ] using h2
    exact mul_eq_one_iff_eq_inv.mpr h3
  · intro ha
    have hinv : ∀ a : A, a⁻¹ = a := fun a => inv_eq_of_mul_eq_one_left (ha a)
    have hg : ∀ g : Multiplicative (ZMod 2), ∀ a : A, φ g a = a := by
      intro g a
      have hcases : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
        revert g
        decide
      rcases hcases with rfl | rfl
      · simp
      · first
          | (rw [hφ]; exact hinv a)
          | simp [hφ, hinv]
    intro x y
    ext
    · simp [hg, mul_comm]
    · simp [mul_comm]
