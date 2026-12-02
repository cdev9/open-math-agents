import OMAStatements.S_mo_106920
import Mathlib

namespace OMA.Aux106920

theorem x0 : (![(-1 : ℝ), 1] : Fin 2 → ℝ) 0 = -1 := by simp

theorem x1 : (![(-1 : ℝ), 1] : Fin 2 → ℝ) 1 = 1 := by simp

theorem weight_eq (xi m : ℝ) :
    OMA.S_mo_106920.irlsWeight (fun r : ℝ => r ^ 4) xi m = 4 * (xi - m) ^ 2 := by
  unfold OMA.S_mo_106920.irlsWeight
  have hd : deriv (fun r : ℝ => r ^ 4) |xi - m| = 4 * |xi - m| ^ 3 := by
    have h := (hasDerivAt_pow 4 |xi - m|).deriv
    simpa using h
  rw [hd]
  by_cases h : xi - m = 0
  · rw [h]
    simp
  · have h' : |xi - m| ≠ 0 := abs_ne_zero.mpr h
    rw [← sq_abs (xi - m), div_eq_iff h']
    ring

theorem step_eq (m : ℝ) :
    OMA.S_mo_106920.irlsStep (fun r : ℝ => r ^ 4) ![(-1 : ℝ), 1] m = -2 * m / (1 + m ^ 2) := by
  unfold OMA.S_mo_106920.irlsStep
  rw [Fin.sum_univ_two, Fin.sum_univ_two, x0, x1, weight_eq, weight_eq]
  have h : (1 + m ^ 2) ≠ 0 := by positivity
  have h2 : (4 * (-1 - m) ^ 2 + 4 * (1 - m) ^ 2) ≠ 0 := by
    have e : 4 * (-1 - m) ^ 2 + 4 * (1 - m) ^ 2 = 8 + 8 * m ^ 2 := by ring
    rw [e]
    positivity
  rw [div_eq_div_iff h2 h]
  ring

theorem gsq_le (x : ℝ) : (-2 * x / (1 + x ^ 2)) ^ 2 ≤ 1 := by
  rw [div_pow, div_le_one (by positivity)]
  nlinarith [sq_nonneg (1 - x ^ 2)]

theorem gsq_ge (x : ℝ) (hx : x ^ 2 ≤ 1) : x ^ 2 ≤ (-2 * x / (1 + x ^ 2)) ^ 2 := by
  rw [div_pow, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx))
    (by positivity : (0:ℝ) ≤ 3 + x ^ 2)]

end OMA.Aux106920

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_106920.main := by
  refine ⟨fun r : ℝ => r ^ 4, ?_, ?_, ?_, ![(-1 : ℝ), 1], ?_⟩
  · exact Even.convexOn_pow ⟨2, rfl⟩
  · exact differentiable_pow 4
  · intro a ha b hb hab
    exact pow_le_pow_left₀ ha hab 4
  · intro m hstep hne hcrit
    have hstep' : ∀ k, m (k + 1) = -2 * m k / (1 + m k ^ 2) := by
      intro k
      rw [hstep k, OMA.Aux106920.step_eq]
    have hm0a : m 0 ≠ -1 := by
      have h := hne 0
      rw [OMA.Aux106920.x0] at h
      exact h
    have hm0b : m 0 ≠ 1 := by
      have h := hne 1
      rw [OMA.Aux106920.x1] at h
      exact h
    have hm00 : m 0 ≠ 0 := by
      intro h0
      apply hcrit
      rw [Fin.sum_univ_two, OMA.Aux106920.x0, OMA.Aux106920.x1, OMA.Aux106920.weight_eq,
        OMA.Aux106920.weight_eq, h0]
      norm_num
    have hne1 : ∀ k, m k ≠ 1 ∧ m k ≠ -1 := by
      intro k
      induction k with
      | zero => exact ⟨hm0b, hm0a⟩
      | succ k ih =>
        have hpos : (1 + m k ^ 2) ≠ 0 := by positivity
        constructor
        · intro h
          rw [hstep' k, div_eq_iff hpos] at h
          have h2 : (m k + 1) ^ 2 = 0 := by linear_combination (-1 : ℝ) * h
          have h3 : m k + 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h2
          apply ih.2
          linarith
        · intro h
          rw [hstep' k, div_eq_iff hpos] at h
          have h2 : (m k - 1) ^ 2 = 0 := by linear_combination h
          have h3 : m k - 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h2
          apply ih.1
          linarith
    refine ⟨?_, ?_⟩
    · intro k
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [OMA.Aux106920.x0, OMA.Aux106920.weight_eq]
        have h : (-1 - m k) ≠ 0 := by
          intro h
          apply (hne1 k).2
          linarith
        exact mul_pos (by norm_num) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h)))
      · rw [OMA.Aux106920.x1, OMA.Aux106920.weight_eq]
        have h : (1 - m k) ≠ 0 := by
          intro h
          apply (hne1 k).1
          linarith
        exact mul_pos (by norm_num) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h)))
    · rintro ⟨L, hL⟩
      have hL1 : Tendsto (fun k => m (k + 1)) atTop (nhds L) :=
        (Filter.tendsto_add_atTop_iff_nat 1).mpr hL
      have hcont : Continuous (fun x : ℝ => -2 * x / (1 + x ^ 2)) := by
        apply Continuous.div (by fun_prop) (by fun_prop)
        intro x
        positivity
      have hg : Tendsto (fun k => -2 * m k / (1 + m k ^ 2)) atTop
          (nhds (-2 * L / (1 + L ^ 2))) := (hcont.tendsto L).comp hL
      have hfun : (fun k => m (k + 1)) = fun k => -2 * m k / (1 + m k ^ 2) := funext hstep'
      rw [hfun] at hL1
      have hLeq : L = -2 * L / (1 + L ^ 2) := tendsto_nhds_unique hL1 hg
      have hL0 : L = 0 := by
        have h1 : (1 + L ^ 2) ≠ 0 := by positivity
        rw [eq_div_iff h1] at hLeq
        have h2 : L * (3 + L ^ 2) = 0 := by linear_combination hLeq
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · exfalso
          nlinarith [sq_nonneg L]
      have h1 : m 1 = -2 * m 0 / (1 + m 0 ^ 2) := hstep' 0
      have hm1 : m 1 ≠ 0 := by
        rw [h1]
        exact div_ne_zero (mul_ne_zero (by norm_num) hm00) (by positivity)
      have hbound : ∀ k, m 1 ^ 2 ≤ m (k + 1) ^ 2 ∧ m (k + 1) ^ 2 ≤ 1 := by
        intro k
        induction k with
        | zero =>
          show m 1 ^ 2 ≤ m 1 ^ 2 ∧ m 1 ^ 2 ≤ 1
          refine ⟨le_refl _, ?_⟩
          rw [h1]
          exact OMA.Aux106920.gsq_le _
        | succ k ih =>
          have h2 : m (k + 1 + 1) = -2 * m (k + 1) / (1 + m (k + 1) ^ 2) := hstep' (k + 1)
          refine ⟨?_, ?_⟩
          · rw [h2]
            exact ih.1.trans (OMA.Aux106920.gsq_ge _ ih.2)
          · rw [h2]
            exact OMA.Aux106920.gsq_le _
      have hsq : Tendsto (fun k => m k ^ 2) atTop (nhds (L ^ 2)) := hL.pow 2
      have hle : m 1 ^ 2 ≤ L ^ 2 := by
        refine ge_of_tendsto hsq (Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩)
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        exact (hbound j).1
      have hpos : 0 < m 1 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hm1))
      rw [hL0] at hle
      have hz : (0:ℝ) ^ 2 = 0 := by norm_num
      rw [hz] at hle
      exact absurd hle (not_le.mpr hpos)
