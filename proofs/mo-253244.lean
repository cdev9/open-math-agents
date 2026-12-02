import OMAStatements.S_mo_253244
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253244.main := by
  refine ⟨?_, ?_⟩
  · intro A B _ _ ρ z
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun b => ?_⟩
      · have h0 := congrArg SemidirectProduct.left (h (SemidirectProduct.inl a))
        simpa using h0
      · have h1 := congrArg SemidirectProduct.left (h (SemidirectProduct.inr b))
        have h2 := congrArg SemidirectProduct.right (h (SemidirectProduct.inr b))
        exact ⟨by simpa using h1, by simpa using h2⟩
    · rintro ⟨h1, h2⟩ g
      refine SemidirectProduct.ext ?_ ?_
      · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, (h2 g.right).1, h1 g.left]
      · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right]
        exact (h2 g.right).2
  · intro A B _ _ ρ
    constructor
    · rintro ⟨e⟩ b a
      have hcomm : (SemidirectProduct.inr b * SemidirectProduct.inl a : SemidirectProduct A B ρ)
          = SemidirectProduct.inl a * SemidirectProduct.inr b := by
        apply e.injective
        rw [map_mul, map_mul, mul_comm]
      have h0 := congrArg SemidirectProduct.left hcomm
      simpa using h0
    · intro h
      refine ⟨{ toFun := fun z => (z.left, z.right)
                invFun := fun p => ⟨p.1, p.2⟩
                left_inv := fun z => rfl
                right_inv := fun p => rfl
                map_mul' := fun z w => ?_ }⟩
      exact Prod.ext (by simp [h]) (by simp)
