import OMAStatements.S_mo_471711
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by
  intro K _ x₁ y₁ z₁ x₂ y₂ z₂ hx₁ hy₁ hx₂ hy₂ hA hC u v w
  have hu : u = -((y₂⁻¹ * x₂ - y₁⁻¹ * x₁)⁻¹ * (y₂⁻¹ * z₂ - y₁⁻¹ * z₁)) := rfl
  have hv : v = -((x₂⁻¹ * y₂ - x₁⁻¹ * y₁)⁻¹ * (x₂⁻¹ * z₂ - x₁⁻¹ * z₁)) := rfl
  have hw : w = 1 := rfl
  clear_value u v w
  subst hw
  have hAu : (y₂⁻¹ * x₂ - y₁⁻¹ * x₁) * u = -(y₂⁻¹ * z₂ - y₁⁻¹ * z₁) := by
    rw [hu, mul_neg, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  obtain ⟨v', hv'⟩ : ∃ v' : K, v' = -(y₁⁻¹ * x₁ * u) - y₁⁻¹ * z₁ := ⟨_, rfl⟩
  have hy1 : y₁ * v' = -(x₁ * u) - z₁ := by
    rw [hv']
    simp only [mul_sub, mul_neg, ← mul_assoc, mul_inv_cancel₀ hy₁, one_mul]
  have eq1 : x₁ * u + y₁ * v' + z₁ = 0 := by
    rw [hy1]
    abel
  have h2 : y₂⁻¹ * x₂ * u + v' + y₂⁻¹ * z₂ = 0 := by
    have e : y₂⁻¹ * x₂ * u + v' + y₂⁻¹ * z₂ =
        (y₂⁻¹ * x₂ - y₁⁻¹ * x₁) * u + (y₂⁻¹ * z₂ - y₁⁻¹ * z₁) := by
      rw [hv', sub_mul]
      abel
    rw [e, hAu]
    exact neg_add_cancel _
  have eq2 : x₂ * u + y₂ * v' + z₂ = 0 := by
    have e : y₂ * (y₂⁻¹ * x₂ * u + v' + y₂⁻¹ * z₂) = x₂ * u + y₂ * v' + z₂ := by
      simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hy₂, one_mul]
    rw [← e, h2, mul_zero]
  have g1 : u + x₁⁻¹ * y₁ * v' + x₁⁻¹ * z₁ = 0 := by
    have e : x₁⁻¹ * (x₁ * u + y₁ * v' + z₁) = u + x₁⁻¹ * y₁ * v' + x₁⁻¹ * z₁ := by
      simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ hx₁, one_mul]
    rw [← e, eq1, mul_zero]
  have g2 : u + x₂⁻¹ * y₂ * v' + x₂⁻¹ * z₂ = 0 := by
    have e : x₂⁻¹ * (x₂ * u + y₂ * v' + z₂) = u + x₂⁻¹ * y₂ * v' + x₂⁻¹ * z₂ := by
      simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ hx₂, one_mul]
    rw [← e, eq2, mul_zero]
  have hCv : (x₂⁻¹ * y₂ - x₁⁻¹ * y₁) * v' = -(x₂⁻¹ * z₂ - x₁⁻¹ * z₁) := by
    have e : (x₂⁻¹ * y₂ - x₁⁻¹ * y₁) * v' + (x₂⁻¹ * z₂ - x₁⁻¹ * z₁) =
        (u + x₂⁻¹ * y₂ * v' + x₂⁻¹ * z₂) - (u + x₁⁻¹ * y₁ * v' + x₁⁻¹ * z₁) := by
      rw [sub_mul]
      abel
    rw [g1, g2, sub_zero] at e
    exact eq_neg_of_add_eq_zero_left e
  have hvv : v' = v := by
    have e : v' = (x₂⁻¹ * y₂ - x₁⁻¹ * y₁)⁻¹ * ((x₂⁻¹ * y₂ - x₁⁻¹ * y₁) * v') := by
      rw [← mul_assoc, inv_mul_cancel₀ hC, one_mul]
    rw [e, hCv, hv, mul_neg]
  rw [← hvv, mul_one, mul_one]
  exact ⟨eq1, eq2⟩
