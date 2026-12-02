import OMAStatements.S_arxiv_2608_18402
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_18402.main := by
  intro d P hP β c r hsym hball
  by_contra hlt
  have hlt' : r < ‖c - β‖ := not_le.mp hlt
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) => (2 : ℝ) • β - x) :=
    measurable_const.sub measurable_id
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) => (2 : ℝ) • β - x) ⁻¹' (Metric.closedBall c r)
      = Metric.closedBall ((2 : ℝ) • β - c) r := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    have h0 : (2 : ℝ) • β - x - c = -(x - ((2 : ℝ) • β - c)) := by abel
    rw [h0, norm_neg]
  have hB' : P (Metric.closedBall ((2 : ℝ) • β - c) r) = P (Metric.closedBall c r) := by
    have h1 := Measure.map_apply (μ := P) hmeas
      (Metric.isClosed_closedBall (x := c) (ε := r)).measurableSet
    rw [hsym, hpre] at h1
    exact h1.symm
  have hdisj : Disjoint (Metric.closedBall c r) (Metric.closedBall ((2 : ℝ) • β - c) r) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rw [Metric.mem_closedBall, dist_eq_norm] at hz1 hz2
    have h3 : ‖(2 : ℝ) • (c - β)‖ ≤ 2 * r := by
      have h4 : (2 : ℝ) • (c - β) = (z - ((2 : ℝ) • β - c)) - (z - c) := by
        rw [smul_sub, two_smul, two_smul]
        abel
      rw [h4]
      calc ‖(z - ((2 : ℝ) • β - c)) - (z - c)‖
          ≤ ‖z - ((2 : ℝ) • β - c)‖ + ‖z - c‖ := norm_sub_le _ _
        _ ≤ r + r := add_le_add hz2 hz1
        _ = 2 * r := by ring
    rw [norm_smul, Real.norm_ofNat] at h3
    linarith
  have hunion := measure_union (μ := P) hdisj
    (Metric.isClosed_closedBall (x := (2 : ℝ) • β - c) (ε := r)).measurableSet
  have hle : P (Metric.closedBall c r ∪ Metric.closedBall ((2 : ℝ) • β - c) r) ≤ 1 :=
    prob_le_one
  rw [hunion, hB'] at hle
  have hgt : (1 : ENNReal) < P (Metric.closedBall c r) + P (Metric.closedBall c r) := by
    calc (1 : ENNReal) = 1 / 2 + 1 / 2 := (ENNReal.add_halves 1).symm
      _ < P (Metric.closedBall c r) + P (Metric.closedBall c r) := ENNReal.add_lt_add hball hball
  exact absurd hle (not_le.mpr hgt)
