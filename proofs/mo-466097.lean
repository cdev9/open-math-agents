import OMAStatements.S_mo_466097
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466097.main := by
  intro p q m a b
  constructor
  · rintro ⟨c, d, hzero, hone⟩
    refine ⟨c, ?_⟩
    intro hmem
    let φ : (Fin q → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => ∑ j, v j * d j
        map_add' := by
          intro v w
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by
          intro r v
          simp [Finset.mul_sum, mul_assoc] }
    have hle : Submodule.span (ZMod 2) (Set.range (fun k => OMA.S_mo_466097.row (a k) c))
        ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      show φ (OMA.S_mo_466097.row (a k) c) = 0
      exact hzero k
    have h0 : φ (OMA.S_mo_466097.row b c) = 0 := LinearMap.mem_ker.mp (hle hmem)
    have h1 : φ (OMA.S_mo_466097.row b c) = 1 := hone
    rw [h1] at h0
    exact one_ne_zero h0
  · rintro ⟨c, hc⟩
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hc
    refine ⟨c, fun j => f (fun j' => if j = j' then 1 else 0), ?_, ?_⟩
    · intro k
      have hk : f (OMA.S_mo_466097.row (a k) c) = 0 :=
        LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨k, rfl⟩))
      rw [LinearMap.pi_apply_eq_sum_univ f] at hk
      exact hk
    · have hv := hf
      rw [LinearMap.pi_apply_eq_sum_univ f] at hv
      have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact h2 _ hv
