import OMAStatements.S_mo_438626
import Mathlib

namespace OMA.Aux438626

open OMA.S_mo_438626

lemma normsq (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma T_norm_le (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ T) : ‖p‖ ≤ 2 := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hu : (Real.sqrt 3 * p 0) ^ 2 = 3 * p 0 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hsq : ‖p‖ ^ 2 ≤ 2 ^ 2 := by
    rw [normsq]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3), hu,
      mul_nonneg (by linarith : (0 : ℝ) ≤ p 1 + 1) (by linarith : (0 : ℝ) ≤ 2 - p 1)]
  exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2

lemma ball_sub_T (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ≤ 1) : p ∈ T := by
  have hsq : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
    rw [← normsq]
    nlinarith [norm_nonneg p]
  have hu : (Real.sqrt 3 * p 0) ^ 2 = 3 * p 0 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hw : (Real.sqrt 3 * p 1) ^ 2 = 3 * p 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨by nlinarith [sq_nonneg (p 0)], ?_, ?_⟩
  · nlinarith [sq_nonneg (p 0 - Real.sqrt 3 * p 1), hu, hw, hsq]
  · nlinarith [sq_nonneg (p 0 + Real.sqrt 3 * p 1), hu, hw, hsq]

end OMA.Aux438626

open OMA.Aux438626 OMA.S_mo_438626 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438626.main) := by
  intro h
  have h1 := h (3 / 2) (by norm_num)
  have hρ : ρ₀ = (1 + Real.sqrt 3) / 2 := by
    unfold ρ₀
    have e : Real.pi / 3 / 2 = Real.pi / 6 := by ring
    rw [e, Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    field_simp
  have hup : Metric.hausdorffDist T (Metric.closedBall 0 (3 / 2)) ≤ 1 / 2 := by
    apply Metric.hausdorffDist_le_of_mem_dist (by norm_num)
    · intro x hx
      have hx2 := T_norm_le x hx
      refine ⟨(3 / 4 : ℝ) • x, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      · rw [dist_eq_norm]
        have e : x - (3 / 4 : ℝ) • x = (1 / 4 : ℝ) • x := by module
        rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
    · intro x hx
      rw [mem_closedBall_zero_iff] at hx
      refine ⟨(2 / 3 : ℝ) • x, ?_, ?_⟩
      · apply ball_sub_T
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      · rw [dist_eq_norm]
        have e : x - (2 / 3 : ℝ) • x = (1 / 3 : ℝ) • x := by module
        rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hv : EuclideanSpace.single (1 : Fin 2) (2 : ℝ) ∈ T := by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num
  have hBne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ₀).Nonempty :=
    ⟨0, by
      rw [mem_closedBall_zero_iff, norm_zero, hρ]
      positivity⟩
  have hTb : Bornology.IsBounded T :=
    Metric.isBounded_closedBall.subset (fun p hp => by
      rw [mem_closedBall_zero_iff]
      exact T_norm_le p hp)
  have hfin : Metric.hausdorffEDist T (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ₀) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨_, hv⟩ hBne hTb Metric.isBounded_closedBall
  have hlow1 := Metric.infDist_le_hausdorffDist_of_mem hv hfin
  have hlow2 : 2 - ρ₀ ≤ Metric.infDist (EuclideanSpace.single (1 : Fin 2) (2 : ℝ))
      (Metric.closedBall 0 ρ₀) := by
    rw [Metric.le_infDist hBne]
    intro y hy
    rw [mem_closedBall_zero_iff] at hy
    rw [dist_eq_norm]
    have h9 := norm_sub_norm_le (EuclideanSpace.single (1 : Fin 2) (2 : ℝ)) y
    rw [EuclideanSpace.norm_single] at h9
    norm_num at h9
    linarith
  have hs : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hval : 2 - ρ₀ = (3 - Real.sqrt 3) / 2 := by
    rw [hρ]
    ring
  linarith
