import OMAStatements.S_mo_265387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f hf
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (LinearMap.ext hall)
  have hb := hf Set.univ
  rw [isBounded_iff_forall_norm_le] at hb
  obtain ⟨C, hC⟩ := hb
  have hfv : 0 < |f v| := abs_pos.mpr hv
  have h1 := hC (f (((|C| + 1) / |f v|) • v)) ⟨_, Set.mem_univ _, rfl⟩
  rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div, abs_abs] at h1
  have h2 : |(|C| + 1)| = |C| + 1 := abs_of_nonneg (by positivity)
  rw [h2, div_mul_cancel₀ _ hfv.ne'] at h1
  have := le_abs_self C
  linarith
