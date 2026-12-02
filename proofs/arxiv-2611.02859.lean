import OMAStatements.S_arxiv_2611_02859
import Mathlib

namespace OMA.Aux261102859

theorem core (G φ g : ℝ → ℝ) (C v1 : ℝ) (hC : 0 ≤ C) (hv1 : 0 < v1) (hv1' : v1 < 1)
    (hG : ∀ t, HasDerivAt G (φ t) t)
    (hφ : ∀ t, 0 ≤ t → φ t = g (G t))
    (hG0 : G 0 = 0) (hGnn : ∀ t, 0 ≤ t → 0 ≤ G t)
    (hg : ∀ v, 0 < v → v ≤ v1 → g v ≤ C * v * Real.log (1 / v)) :
    ∀ t, 0 ≤ t → G t = 0 := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 (fun t => (hG t).continuousAt)
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, hne⟩ := hcon
  have hZc : IsClosed (Set.Icc 0 t1 ∩ G ⁻¹' {0}) :=
    isClosed_Icc.inter (isClosed_singleton.preimage hGc)
  have hZne : (Set.Icc 0 t1 ∩ G ⁻¹' {0}).Nonempty := ⟨0, ⟨le_refl 0, ht1⟩, hG0⟩
  have hZb : BddAbove (Set.Icc 0 t1 ∩ G ⁻¹' {0}) := ⟨t1, fun x hx => hx.1.2⟩
  obtain ⟨t0, ht0mem, ht0ub⟩ : ∃ t0, t0 ∈ (Set.Icc 0 t1 ∩ G ⁻¹' {0}) ∧
      ∀ x ∈ (Set.Icc 0 t1 ∩ G ⁻¹' {0}), x ≤ t0 :=
    ⟨sSup (Set.Icc 0 t1 ∩ G ⁻¹' {0}), hZc.csSup_mem hZne hZb, fun x hx => le_csSup hZb hx⟩
  have ht0G : G t0 = 0 := ht0mem.2
  have ht0nn : 0 ≤ t0 := ht0mem.1.1
  have ht0le : t0 ≤ t1 := ht0mem.1.2
  have ht0lt : t0 < t1 := by
    refine lt_of_le_of_ne ht0le ?_
    intro h
    rw [h] at ht0G
    exact hne ht0G
  have hposI : ∀ t, t0 < t → t ≤ t1 → 0 < G t := by
    intro t h1 h2
    have hnn := hGnn t (by linarith)
    rcases hnn.eq_or_lt with h | h
    · exfalso
      have hmem : t ∈ (Set.Icc 0 t1 ∩ G ⁻¹' {0}) := ⟨⟨by linarith, h2⟩, h.symm⟩
      have hle := ht0ub t hmem
      linarith
    · exact h
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.1 (hGc.continuousAt (x := t0)) v1 hv1
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = min t1 (t0 + δ / 2) := ⟨_, rfl⟩
  have ht2a : t0 < t2 := by
    rw [ht2]
    exact lt_min ht0lt (by linarith)
  have ht2b : t2 ≤ t1 := by
    rw [ht2]
    exact min_le_left _ _
  have ht2c : t2 ≤ t0 + δ / 2 := by
    rw [ht2]
    exact min_le_right _ _
  have hsmall : ∀ t, t0 < t → t ≤ t2 → G t < v1 := by
    intro t h1 h2
    have hd : dist t t0 < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    have h3 := hδG hd
    rw [ht0G, Real.dist_eq, sub_zero] at h3
    exact lt_of_abs_lt h3
  have hψ : ∀ x, t0 < x → x ≤ t2 →
      HasDerivAt (fun t => Real.exp (C * t) * (-Real.log (G t)))
        (Real.exp (C * x) * C * (-Real.log (G x)) + Real.exp (C * x) * (-(φ x / G x))) x := by
    intro x h1 h2
    have hGx : G x ≠ 0 := (hposI x h1 (h2.trans ht2b)).ne'
    have he : HasDerivAt (fun t => Real.exp (C * t)) (Real.exp (C * x) * C) x := by
      simpa using ((hasDerivAt_id x).const_mul C).exp
    have hl : HasDerivAt (fun t => -Real.log (G t)) (-(φ x / G x)) x := ((hG x).log hGx).neg
    exact he.mul hl
  have hψnn : ∀ x, t0 < x → x ≤ t2 →
      0 ≤ Real.exp (C * x) * C * (-Real.log (G x)) + Real.exp (C * x) * (-(φ x / G x)) := by
    intro x h1 h2
    have hGx : 0 < G x := hposI x h1 (h2.trans ht2b)
    have hGx1 : G x ≤ v1 := (hsmall x h1 h2).le
    have hb := hg (G x) hGx hGx1
    rw [← hφ x (by linarith)] at hb
    have hlog : Real.log (1 / G x) = -Real.log (G x) := by rw [one_div, Real.log_inv]
    rw [hlog] at hb
    have hdiv : φ x / G x ≤ C * (-Real.log (G x)) := by
      rw [div_le_iff₀ hGx]
      linarith
    have hexp := (Real.exp_pos (C * x)).le
    have hre : Real.exp (C * x) * C * (-Real.log (G x)) + Real.exp (C * x) * (-(φ x / G x))
        = Real.exp (C * x) * (C * (-Real.log (G x)) - φ x / G x) := by ring
    rw [hre]
    exact mul_nonneg hexp (by linarith)
  have hbound : ∀ s, t0 < s → s ≤ t2 →
      Real.exp (C * s) * (-Real.log (G s)) ≤ Real.exp (C * t2) * (-Real.log (G t2)) := by
    intro s h1 h2
    have hmono : MonotoneOn (fun t => Real.exp (C * t) * (-Real.log (G t))) (Set.Icc s t2) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc s t2)
      · intro x hx
        exact (hψ x (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hψ x (by linarith [hx.1]) hx.2.le).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hψ x (by linarith [hx.1]) hx.2.le).deriv]
        exact hψnn x (by linarith [hx.1]) hx.2.le
    exact hmono ⟨le_refl s, h2⟩ ⟨h2, le_refl t2⟩ h2
  obtain ⟨B, hB⟩ : ∃ B, B = Real.exp (C * t2) * (-Real.log (G t2)) := ⟨_, rfl⟩
  have hlow : ∀ s, t0 < s → s ≤ t2 → Real.exp (-B) ≤ G s := by
    intro s h1 h2
    have hGs : 0 < G s := hposI s h1 (h2.trans ht2b)
    have hGs1 : G s < 1 := (hsmall s h1 h2).trans hv1'
    have hlogneg : 0 < -Real.log (G s) := by
      have hln := Real.log_neg hGs hGs1
      linarith
    have hexp1 : 1 ≤ Real.exp (C * s) := Real.one_le_exp (mul_nonneg hC (by linarith))
    have h3 := hbound s h1 h2
    rw [← hB] at h3
    have h4 : 1 * (-Real.log (G s)) ≤ Real.exp (C * s) * (-Real.log (G s)) :=
      mul_le_mul_of_nonneg_right hexp1 hlogneg.le
    rw [← Real.le_log_iff_exp_le hGs]
    linarith
  obtain ⟨δ', hδ', hδG'⟩ :=
    Metric.continuousAt_iff.1 (hGc.continuousAt (x := t0)) (Real.exp (-B)) (Real.exp_pos _)
  have hm : 0 < min δ' (t2 - t0) := lt_min hδ' (by linarith)
  have hm1 : min δ' (t2 - t0) ≤ δ' := min_le_left _ _
  have hm2 : min δ' (t2 - t0) ≤ t2 - t0 := min_le_right _ _
  have h1 : t0 < t0 + min δ' (t2 - t0) / 2 := by linarith
  have h2 : t0 + min δ' (t2 - t0) / 2 ≤ t2 := by linarith
  have hd : dist (t0 + min δ' (t2 - t0) / 2) t0 < δ' := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  have h5 := hδG' hd
  rw [ht0G, Real.dist_eq, sub_zero] at h5
  have h6 := hlow _ h1 h2
  have h7 := lt_of_abs_lt h5
  linarith

end OMA.Aux261102859

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02859.main := by
  intro g S hg halt hS hSnn hSint
  have hφc : Continuous (fun r : ℝ => g (S (max r 0))) := by
    have h1 : ContinuousOn (fun v => g (S v)) (Set.Ici 0) :=
      hg.comp hS (fun v hv => hSnn v hv)
    exact h1.comp_continuous (continuous_id.max continuous_const) (fun r => le_max_right r 0)
  have hGd : ∀ t, HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, g (S (max r 0)))
      (g (S (max t 0))) t :=
    fun t => (hφc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hGS : ∀ t, 0 ≤ t → (∫ r in (0 : ℝ)..t, g (S (max r 0))) = S t := by
    intro t ht
    rw [hSint t ht]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le ht] at hr
    simp only [max_eq_left hr.1]
  obtain ⟨C, v1, hC, hv1, hv1', hgb⟩ : ∃ C v1 : ℝ, 0 ≤ C ∧ 0 < v1 ∧ v1 < 1 ∧
      ∀ v, 0 < v → v ≤ v1 → g v ≤ C * v * Real.log (1 / v) := by
    rcases halt with ⟨M, hM⟩ | ⟨C, v₀, hv₀, hC⟩
    · refine ⟨|M|, Real.exp (-1), abs_nonneg _, Real.exp_pos _, ?_, ?_⟩
      · have hlt := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
        rw [Real.exp_zero] at hlt
        exact hlt
      · intro v hv hv'
        have h1 := hM v hv.le
        have hlog : 1 ≤ Real.log (1 / v) := by
          rw [one_div, Real.log_inv]
          have hl : Real.log v ≤ -1 := by
            rw [Real.log_le_iff_le_exp hv]
            exact hv'
          linarith
        have h2 : M * v ≤ |M| * v := mul_le_mul_of_nonneg_right (le_abs_self M) hv.le
        have h3 : |M| * v ≤ |M| * v * Real.log (1 / v) :=
          le_mul_of_one_le_right (by positivity) hlog
        linarith
    · refine ⟨|C|, min v₀ (1 / 2), abs_nonneg _, lt_min hv₀ (by norm_num),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
      intro v hv hv'
      have h1 := hC v hv (hv'.trans (min_le_left _ _))
      have hv2 : v ≤ 1 / 2 := hv'.trans (min_le_right _ _)
      have hlog : 0 ≤ Real.log (1 / v) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hv]
        linarith
      have h2 : C * v * Real.log (1 / v) ≤ |C| * v * Real.log (1 / v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hv.le) hlog
      linarith
  intro t ht
  rw [← hGS t ht]
  refine OMA.Aux261102859.core (fun u => ∫ r in (0 : ℝ)..u, g (S (max r 0)))
    (fun t => g (S (max t 0))) g C v1 hC hv1 hv1' hGd ?_ ?_ ?_ hgb t ht
  · intro t ht
    show g (S (max t 0)) = g (∫ r in (0 : ℝ)..t, g (S (max r 0)))
    rw [hGS t ht, max_eq_left ht]
  · show (∫ r in (0 : ℝ)..(0 : ℝ), g (S (max r 0))) = 0
    exact intervalIntegral.integral_same
  · intro t ht
    show 0 ≤ ∫ r in (0 : ℝ)..t, g (S (max r 0))
    rw [hGS t ht]
    exact hSnn t ht
