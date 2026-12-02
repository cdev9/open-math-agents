import OMAStatements.S_mo_296987
import Mathlib

namespace OMA.Aux296987

open OMA.S_mo_296987 MeasureTheory Filter Topology

lemma one_lt_e : (1 : ℝ) < Real.exp 1 := by
  have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
  linarith

lemma hasDerivAt_F (z : ℝ) (hz : 1 < z) : HasDerivAt (fun y : ℝ => -(Real.exp 1 ^ 2 / 2) * (((Real.log y)⁻¹ ^ 2 + 2 * (Real.log y)⁻¹) * y⁻¹)) (z * ρ z) z := by
  have hz0 : z ≠ 0 := ne_of_gt (by linarith)
  have hL : 0 < Real.log z := Real.log_pos hz
  have hLne : Real.log z ≠ 0 := hL.ne'
  have hlog := Real.hasDerivAt_log hz0
  have hLi := hlog.inv hLne
  have hsum := (hLi.pow 2).add (hLi.const_mul 2)
  have hprod := hsum.mul (hasDerivAt_inv hz0)
  have hF := hprod.const_mul (-(Real.exp 1 ^ 2 / 2))
  refine hF.congr_deriv ?_
  unfold ρ
  simp only [Pi.inv_apply, Pi.pow_apply, Pi.add_apply]
  field_simp
  first
    | ring1
    | linear_combination 2 * (mul_inv_cancel₀ hLne)

lemma part1 : (∫ z in Set.Ioi (Real.exp 1), z * ρ z) = 3 / 2 * Real.exp 1 := by
  have he := one_lt_e
  have hderiv : ∀ x ∈ Set.Ioi (Real.exp 1), HasDerivAt (fun y : ℝ => -(Real.exp 1 ^ 2 / 2) * (((Real.log y)⁻¹ ^ 2 + 2 * (Real.log y)⁻¹) * y⁻¹)) (x * ρ x) x :=
    fun x hx => hasDerivAt_F x (lt_trans he hx)
  have hcont : ContinuousWithinAt (fun y : ℝ => -(Real.exp 1 ^ 2 / 2) * (((Real.log y)⁻¹ ^ 2 + 2 * (Real.log y)⁻¹) * y⁻¹)) (Set.Ici (Real.exp 1)) (Real.exp 1) :=
    (hasDerivAt_F _ he).continuousAt.continuousWithinAt
  have hpos : ∀ x ∈ Set.Ioi (Real.exp 1), 0 ≤ x * ρ x := by
    intro x hx
    have hx1 : 1 < x := lt_trans he hx
    have hL : 0 < Real.log x := Real.log_pos hx1
    have hx0 : 0 < x := by linarith
    unfold ρ
    positivity
  have t1 : Tendsto (fun y : ℝ => (Real.log y)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have t2 : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have ht : Tendsto (fun y : ℝ => -(Real.exp 1 ^ 2 / 2) * (((Real.log y)⁻¹ ^ 2 + 2 * (Real.log y)⁻¹) * y⁻¹)) atTop (𝓝 (-(Real.exp 1 ^ 2 / 2) * (((0 : ℝ) ^ 2 + 2 * 0) * 0))) :=
    (((t1.pow 2).add (t1.const_mul 2)).mul t2).const_mul _
  have h0 : -(Real.exp 1 ^ 2 / 2) * (((0 : ℝ) ^ 2 + 2 * 0) * 0) = 0 := by ring
  rw [h0] at ht
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos ht]
  beta_reduce
  rw [Real.log_exp]
  have hne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  field_simp <;> ring

lemma part2 : ¬ IntegrableOn (fun z => z ^ 2 * ρ z) (Set.Ioi (Real.exp 1)) := by
  intro hint
  have he := one_lt_e
  have hG : ∀ x ∈ Set.Ioi (Real.exp 1),
      HasDerivAt (fun y => Real.log (Real.log y)) (x⁻¹ / Real.log x) x := by
    intro x hx
    have hx1 : 1 < x := lt_trans he hx
    have hL : 0 < Real.log x := Real.log_pos hx1
    have hx0 : x ≠ 0 := ne_of_gt (by linarith)
    exact (Real.hasDerivAt_log hx0).log hL.ne'
  have hint2 : IntegrableOn (fun x : ℝ => x⁻¹ / Real.log x) (Set.Ioi (Real.exp 1)) := by
    unfold IntegrableOn at hint ⊢
    refine Integrable.mono' hint ?_ ?_
    · exact (measurable_inv.div Real.measurable_log).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun x hx => ?_
      have hx1 : 1 < x := lt_trans he hx
      have hL : 0 < Real.log x := Real.log_pos hx1
      have hx0 : 0 < x := by linarith
      have hLne : Real.log x ≠ 0 := hL.ne'
      have hxne : x ≠ 0 := hx0.ne'
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hE : (0 : ℝ) ≤ Real.exp 1 ^ 2 - 1 := by nlinarith
      have key : x ^ 2 * ρ x - x⁻¹ / Real.log x =
          ((Real.exp 1 ^ 2 - 1) * 2 * Real.log x ^ 2 + Real.exp 1 ^ 2 * (2 + 3 * Real.log x)) /
            (2 * x * Real.log x ^ 3) := by
        unfold ρ
        field_simp <;> ring
      have hnum : 0 ≤ (Real.exp 1 ^ 2 - 1) * 2 * Real.log x ^ 2 +
          Real.exp 1 ^ 2 * (2 + 3 * Real.log x) :=
        add_nonneg (mul_nonneg (mul_nonneg hE (by norm_num)) (sq_nonneg _)) (by positivity)
      have hnn : 0 ≤ x ^ 2 * ρ x - x⁻¹ / Real.log x := by
        rw [key]
        exact div_nonneg hnum (by positivity)
      linarith
  have hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hG hint2
  have hatTop : Tendsto (fun y => Real.log (Real.log y)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  exact not_tendsto_nhds_of_tendsto_atTop hatTop _ hlim

end OMA.Aux296987

theorem OMA.solution : type_of% @OMA.S_mo_296987.main :=
  ⟨OMA.Aux296987.part1, OMA.Aux296987.part2⟩
