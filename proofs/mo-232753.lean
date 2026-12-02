import OMAStatements.S_mo_232753
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232753.main := by
  intro A N K _ _ _ α θ β γ hθ
  have hθ' : ∀ (k : K) (p : A ⋊[α] N), θ k p = ⟨β k p.left, γ k p.right⟩ := by
    intro k p
    obtain ⟨a, n⟩ := p
    exact hθ k a n
  have key : ∀ (k : K) (n : N) (a : A), β k (α n a) = α (γ k n) (β k a) := by
    intro k n a
    have hm : (⟨1, n⟩ : A ⋊[α] N) * ⟨a, 1⟩ = ⟨α n a, n⟩ := by
      ext <;> simp
    have h := map_mul (θ k) (⟨1, n⟩ : A ⋊[α] N) ⟨a, 1⟩
    rw [hm, hθ, hθ, hθ] at h
    have h2 := congrArg SemidirectProduct.left h
    simpa using h2
  let δ : (N ⋊[γ] K) →* MulAut A :=
    { toFun := fun p => α p.left * β p.right
      map_one' := by simp
      map_mul' := by
        intro p q
        ext a
        simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul,
          MulAut.mul_apply]
        rw [key] }
  have hδ : ∀ (p : N ⋊[γ] K) (a : A), δ p a = α p.left (β p.right a) := fun p a => rfl
  let e : ((A ⋊[α] N) ⋊[θ] K) ≃* (A ⋊[δ] (N ⋊[γ] K)) :=
    { toFun := fun p => ⟨p.left.left, ⟨p.left.right, p.right⟩⟩
      invFun := fun p => ⟨⟨p.left, p.right.left⟩, p.right.right⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl
      map_mul' := by
        intro p q
        ext
        · simp [hθ', hδ]
        · simp [hθ']
        · simp }
  exact ⟨δ, e, fun n k a => rfl, fun a n k => rfl⟩
