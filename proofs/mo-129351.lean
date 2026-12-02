import OMAStatements.S_mo_129351
import Mathlib

namespace OMA.Aux129351

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma rk_apply (x y z : H) : ((innerSL ℂ x).smulRight y : H →L[ℂ] H) z = inner ℂ x z • y := rfl

lemma proj_le (v : ℕ → H) (hv : Orthonormal ℂ v) (m : ℕ) (w : H) :
    ‖∑ i ∈ Finset.range m, inner ℂ (v i) w • v i‖ ≤ ‖w‖ := by
  have h1 : ‖∑ i ∈ Finset.range m, inner ℂ (v i) w • v i‖ ^ 2 =
      ∑ i ∈ Finset.range m, ‖inner ℂ (v i) w‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hv.inner_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have h2 := hv.sum_inner_products_le w (s := Finset.range m)
  have h3 : ‖∑ i ∈ Finset.range m, inner ℂ (v i) w • v i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [h1]
    exact h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h3

end OMA.Aux129351

open OMA.Aux129351 in
theorem OMA.solution : type_of% @OMA.S_mo_129351.main := by
  intro H _ _ _ v hv n
  have hinner : ∀ i j : ℕ, inner ℂ (v i) (v j) = if i = j then (1 : ℂ) else 0 :=
    orthonormal_iff_ite.mp hv
  have hnorm : ∀ i, ‖v i‖ = 1 := hv.1
  refine ⟨fun i => ((innerSL ℂ (v 0)).smulRight (v i) : H →L[ℂ] H), fun i => ((innerSL ℂ (v i)).smulRight (v 0) : H →L[ℂ] H), ?_, ?_⟩
  · intro X Y hX hY
    show ‖∑ i : Fin (n + 1), ((innerSL ℂ (v 0)).smulRight (v i) : H →L[ℂ] H) * X * ((innerSL ℂ (v i)).smulRight (v 0) : H →L[ℂ] H) * Y‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    have happ : (∑ i : Fin (n + 1), ((innerSL ℂ (v 0)).smulRight (v i) : H →L[ℂ] H) * X * ((innerSL ℂ (v i)).smulRight (v 0) : H →L[ℂ] H) * Y) z =
        inner ℂ (v 0) (X (v 0)) •
          ∑ i ∈ Finset.range (n + 1), inner ℂ (v i) (Y z) • v i := by
      rw [ContinuousLinearMap.sum_apply, Finset.smul_sum,
        ← Fin.sum_univ_eq_sum_range
          (fun i => inner ℂ (v 0) (X (v 0)) • (inner ℂ (v i) (Y z) • v i)) (n + 1)]
      apply Finset.sum_congr rfl
      intro i _
      simp only [ContinuousLinearMap.mul_apply, rk_apply, map_smul, inner_smul_right, smul_smul]
      rw [mul_comm]
    rw [happ, norm_smul, one_mul]
    have h1 : ‖inner ℂ (v 0) (X (v 0))‖ ≤ 1 := by
      have e1 : ‖inner ℂ (v 0) (X (v 0))‖ ≤ ‖v 0‖ * ‖X (v 0)‖ := norm_inner_le_norm _ _
      have e2 : ‖X (v 0)‖ ≤ ‖X‖ * ‖v 0‖ := X.le_opNorm _
      rw [hnorm 0] at e1 e2
      linarith
    have h2 := proj_le v hv (n + 1) (Y z)
    have h3 : ‖Y z‖ ≤ ‖z‖ := by
      have e3 : ‖Y z‖ ≤ ‖Y‖ * ‖z‖ := Y.le_opNorm z
      nlinarith [norm_nonneg z]
    calc ‖inner ℂ (v 0) (X (v 0))‖ *
          ‖∑ i ∈ Finset.range (n + 1), inner ℂ (v i) (Y z) • v i‖
        ≤ 1 * ‖Y z‖ := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ ≤ ‖z‖ := by linarith
  · show ((n : ℝ) + 1) ≤ ‖∑ i : Fin (n + 1), ((innerSL ℂ (v i)).smulRight (v 0) : H →L[ℂ] H) * ((innerSL ℂ (v 0)).smulRight (v i) : H →L[ℂ] H)‖
    have hT : (∑ i : Fin (n + 1), ((innerSL ℂ (v i)).smulRight (v 0) : H →L[ℂ] H) * ((innerSL ℂ (v 0)).smulRight (v i) : H →L[ℂ] H)) (v 0) =
        (n + 1) • v 0 := by
      rw [ContinuousLinearMap.sum_apply]
      simp [rk_apply, hnorm]
    have e : ((n + 1) • v 0 : H) = ((n + 1 : ℕ) : ℂ) • v 0 :=
      (Nat.cast_smul_eq_nsmul ℂ (n + 1) (v 0)).symm
    have h1 := (∑ i : Fin (n + 1), ((innerSL ℂ (v i)).smulRight (v 0) : H →L[ℂ] H) * ((innerSL ℂ (v 0)).smulRight (v i) : H →L[ℂ] H)).le_opNorm (v 0)
    rw [hT, e, norm_smul, hnorm 0, mul_one, mul_one, Complex.norm_natCast] at h1
    push_cast at h1
    exact h1
