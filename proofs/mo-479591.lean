import OMAStatements.S_mo_479591
import Mathlib

namespace OMA.Aux479591

noncomputable def cx (k : ℝ) (s : ℝ) : ℝ × ℝ := (Real.cos (k * s), Real.sin (k * s))

lemma cx_contDiff (k : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cx k) := by
  unfold cx
  fun_prop

lemma cx_hasDerivAt (k s : ℝ) :
    HasDerivAt (cx k) (-Real.sin (k * s) * k, Real.cos (k * s) * k) s := by
  have h1 : HasDerivAt (fun t : ℝ => k * t) k s := by
    simpa using (hasDerivAt_id s).const_mul k
  have hc := (Real.hasDerivAt_cos (k * s)).comp s h1
  have hs := (Real.hasDerivAt_sin (k * s)).comp s h1
  exact hc.prodMk hs

lemma cx_integrand (k s : ℝ) :
    (-(cx k s).2) * (deriv (cx k) s).1 + (cx k s).1 * (deriv (cx k) s).2 = k := by
  rw [(cx_hasDerivAt k s).deriv]
  show -(Real.sin (k * s)) * (-Real.sin (k * s) * k) + Real.cos (k * s) * (Real.cos (k * s) * k) = k
  linear_combination k * Real.sin_sq_add_cos_sq (k * s)

end OMA.Aux479591

theorem OMA.solution : type_of% @OMA.S_mo_479591.main := by
  refine ⟨OMA.Aux479591.cx (2 * Real.pi), OMA.Aux479591.cx (4 * Real.pi),
    OMA.Aux479591.cx_contDiff _, OMA.Aux479591.cx_contDiff _, ?_, ?_, ?_,
    fun p => -p.2, fun p => p.1, ?_, ?_, ?_⟩
  · intro s
    unfold OMA.Aux479591.cx
    have h : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
    rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro s
    unfold OMA.Aux479591.cx
    have h : 4 * Real.pi * (s + 1) = 4 * Real.pi * s + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [h, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  · ext p
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨s / 2, ⟨by linarith, by linarith⟩, ?_⟩
      unfold OMA.Aux479591.cx
      have h : 4 * Real.pi * (s / 2) = 2 * Real.pi * s := by ring
      rw [h]
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      by_cases hle : 2 * s ≤ 1
      · refine ⟨2 * s, ⟨by linarith, hle⟩, ?_⟩
        unfold OMA.Aux479591.cx
        have h : 2 * Real.pi * (2 * s) = 4 * Real.pi * s := by ring
        rw [h]
      · refine ⟨2 * s - 1, ⟨by linarith, by linarith⟩, ?_⟩
        unfold OMA.Aux479591.cx
        have h : 2 * Real.pi * (2 * s - 1) = 4 * Real.pi * s - 2 * Real.pi := by ring
        rw [h, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  · exact contDiff_snd.neg
  · exact contDiff_fst
  · simp only [OMA.Aux479591.cx_integrand, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    intro h
    linarith [Real.pi_pos]
