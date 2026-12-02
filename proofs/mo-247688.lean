import OMAStatements.S_mo_247688
import Mathlib

open MeasureTheory
open scoped ContDiff

namespace OMA.Aux247688

/-- The base bump: equal to one on the unit ball and zero outside the ball of radius two. -/
noncomputable def B (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.smoothTransition (2 - ‖x‖ ^ 2)

lemma B_contDiff (d : ℕ) : ContDiff ℝ ∞ (B d) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma B_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ B d x :=
  Real.smoothTransition.nonneg _

lemma B_zero_of_lt (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (hx : 2 < ‖x‖) : B d x = 0 := by
  unfold B
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [norm_nonneg x]

lemma B_compact (d : ℕ) : HasCompactSupport (B d) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) (by
    intro x hx
    apply B_zero_of_lt
    simpa [Metric.mem_closedBall, dist_zero_right] using hx)

lemma B_origin (d : ℕ) : B d 0 = 1 := by
  unfold B
  apply Real.smoothTransition.one_of_one_le
  norm_num

lemma B_int_pos (d : ℕ) : 0 < ∫ x, B d x :=
  (B_contDiff d).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (B_compact d)
    (B_nonneg d) (x := 0) (by rw [B_origin]; exact one_ne_zero)

lemma fderiv_scaled (d : ℕ) (c lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => c * B d (lam • y)) x = (c * lam) • fderiv ℝ (B d) (lam • x) := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => lam • y)
      (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).const_smul lam
  have h2 : HasFDerivAt (B d) (fderiv ℝ (B d) (lam • x)) (lam • x) :=
    (((B_contDiff d).differentiable (by simp)) (lam • x)).hasFDerivAt
  have h3 : HasFDerivAt (fun y => c * B d (lam • y))
      (c • (fderiv ℝ (B d) (lam • x)).comp
        (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    (h2.comp x h1).const_mul c
  rw [h3.fderiv]
  ext v
  simp [mul_assoc]

end OMA.Aux247688

open OMA.Aux247688 in
theorem OMA.solution : type_of% @OMA.S_mo_247688.main := by
  refine ⟨1, one_pos, fun d => ?_⟩
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∫ x, B d x := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = ∫ x, ‖fderiv ℝ (B d) x‖ := ⟨_, rfl⟩
  have hI : 0 < I := by rw [hIdef]; exact B_int_pos d
  have hG : 0 ≤ G := by rw [hGdef]; exact integral_nonneg (fun x => norm_nonneg _)
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = I / (G + 1) := ⟨_, rfl⟩
  have hlam : 0 < lam := by rw [hlamdef]; positivity
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = lam ^ d / I := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  have hK : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => c * B d (lam • x)) :=
    contDiff_const.mul ((B_contDiff d).comp (contDiff_const_smul lam))
  have hcomp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) => c * B d (lam • x)) := by
    refine HasCompactSupport.intro
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 / lam)) ?_
    intro x hx
    have hx' : 2 / lam < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have h2 : 2 < ‖lam • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      have := (div_lt_iff₀' hlam).mp hx'
      linarith
    simp [B_zero_of_lt d _ h2]
  refine ⟨fun x => c * B d (lam • x),
    fun r => c * Real.smoothTransition (2 - (lam * r) ^ 2), ?_, hK, hcomp, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [B, norm_smul, abs_of_pos hlam]
  · intro x
    exact mul_nonneg hc.le (B_nonneg d _)
  · rw [integral_const_mul, Measure.integral_comp_smul volume (B d) lam, ← hIdef]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    rw [abs_of_pos (by positivity), hcdef]
    field_simp
  · exact ((hK.continuous_fderiv (by simp)).norm).integrable_of_hasCompactSupport
      (hcomp.fderiv ℝ).norm
  · have hform : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (fun y => c * B d (lam • y)) x‖ =
          (c * lam) * ‖fderiv ℝ (B d) (lam • x)‖ := by
      intro x
      rw [fderiv_scaled, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp_rw [hform]
    rw [integral_const_mul,
      Measure.integral_comp_smul volume (fun y => ‖fderiv ℝ (B d) y‖) lam, ← hGdef]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    rw [abs_of_pos (by positivity)]
    have hval : c * lam * ((lam ^ d)⁻¹ * G) = G / (G + 1) := by
      rw [hcdef, hlamdef]
      field_simp
    rw [hval]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
