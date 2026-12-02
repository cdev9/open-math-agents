import OMAStatements.S_mo_467403
import Mathlib

namespace OMA.Aux467403
open OMA.S_mo_467403

lemma eval_nil (t : ℝ) : eval [] t = 0 := by simp [eval]

lemma eval_cons (p : ℝ × ℝ) (L : ExpSum) (t : ℝ) :
    eval (p :: L) t = p.1 * Real.exp (p.2 * t) + eval L t := by simp [eval]

lemma eval_append (L R : ExpSum) (t : ℝ) : eval (L ++ R) t = eval L t + eval R t := by
  simp [eval]

lemma eval_map_mul (p : ℝ × ℝ) (R : ExpSum) (t : ℝ) :
    eval (R.map fun q => (p.1 * q.1, p.2 + q.2)) t = p.1 * Real.exp (p.2 * t) * eval R t := by
  induction R with
  | nil => simp [eval]
  | cons q R ih =>
    rw [List.map_cons, eval_cons, ih, eval_cons]
    simp only
    rw [add_mul, Real.exp_add]
    ring

lemma eval_mul (L R : ExpSum) (t : ℝ) : eval (mul L R) t = eval L t * eval R t := by
  induction L with
  | nil => simp [mul, eval]
  | cons p L ih =>
    have h : mul (p :: L) R = (R.map fun q => (p.1 * q.1, p.2 + q.2)) ++ mul L R := by
      simp [mul]
    rw [h, eval_append, eval_map_mul, ih, eval_cons]
    ring

lemma eval_scale (c : ℝ) (L : ExpSum) (t : ℝ) : eval (scale c L) t = c * eval L t := by
  induction L with
  | nil => simp [scale, eval]
  | cons p L ih =>
    have h : scale c (p :: L) = (c * p.1, p.2) :: scale c L := by simp [scale]
    rw [h, eval_cons, ih, eval_cons]
    ring

lemma eval_powers (L : ExpSum) (k : ℕ) (t : ℝ) : eval (powers L k) t = (eval L t) ^ k := by
  induction k with
  | zero => simp [powers, eval]
  | succ k ih => rw [powers, eval_mul, ih, pow_succ]

lemma continuous_eval (L : ExpSum) : Continuous (eval L) := by
  induction L with
  | nil =>
    have h : eval [] = fun _ => (0 : ℝ) := by
      funext t
      exact eval_nil t
    rw [h]
    exact continuous_const
  | cons p L ih =>
    have h : eval (p :: L) = fun t => p.1 * Real.exp (p.2 * t) + eval L t := by
      funext t
      exact eval_cons p L t
    rw [h]
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add ih

lemma int_exp (c a b : ℝ) (hc : c ≠ 0) :
    ∫ t in a..b, Real.exp (c * t) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t => Real.exp (c * t) / c) (Real.exp (c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have h2 := (h1.exp).div_const c
    have e : Real.exp (c * x) = Real.exp (c * x) * c / c := by field_simp
    rw [e]
    exact h2
  have hint : IntervalIntegrable (fun x => Real.exp (c * x)) MeasureTheory.volume a b :=
    Continuous.intervalIntegrable
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

lemma int_term (a b : ℝ) (p : ℝ × ℝ) :
    ∫ t in a..b, p.1 * Real.exp (p.2 * t) = integralTerm a b p := by
  unfold integralTerm
  rw [intervalIntegral.integral_const_mul]
  by_cases h : p.2 = 0
  · rw [if_pos h, h]
    simp
  · rw [if_neg h, int_exp p.2 a b h]

lemma integral_eval (a b : ℝ) (L : ExpSum) :
    ∫ t in a..b, eval L t = (L.map (integralTerm a b)).sum := by
  induction L with
  | nil => simp [eval]
  | cons p L ih =>
    simp only [eval_cons]
    rw [intervalIntegral.integral_add, int_term, ih, List.map_cons, List.sum_cons]
    · exact Continuous.intervalIntegrable (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))) _ _
    · exact (continuous_eval L).intervalIntegrable _ _

lemma terms_eq (A B : ExpSum) (M a b : ℝ) (k : ℕ) :
    terms A B M a b k = ∫ t in a..b,
      M⁻¹ * (eval A t * eval B t) * (1 + -M⁻¹ * (eval B t * eval B t)) ^ k := by
  unfold terms
  rw [← integral_eval]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  rw [eval_mul, eval_scale, eval_mul, eval_powers, eval_cons, eval_scale, eval_mul]
  simp

end OMA.Aux467403

theorem OMA.solution : type_of% @OMA.S_mo_467403.main := by
  intro A B a b hab hB
  have hcA := OMA.Aux467403.continuous_eval A
  have hcB := OMA.Aux467403.continuous_eval B
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcB.continuousOn (s := Set.Icc a b))
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hcA.mul hcB).continuousOn (s := Set.Icc a b))
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    ((hcB.abs).continuousOn (s := Set.Icc a b))
  have hne0 : OMA.S_mo_467403.eval B t0 ≠ 0 := hB t0 ht0
  have hC1pos : 0 ≤ C1 := le_trans (norm_nonneg _) (hC1 a (Set.left_mem_Icc.mpr hab))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C1 ^ 2 + 1 := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    rw [hM]
    positivity
  have hMi : 0 < M⁻¹ := inv_pos.mpr hMpos
  refine ⟨M, hMpos, ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 - M⁻¹ * (OMA.S_mo_467403.eval B t0) ^ 2 := ⟨_, rfl⟩
  have key : ∀ t ∈ Set.Icc a b,
      0 ≤ 1 + -M⁻¹ * (OMA.S_mo_467403.eval B t * OMA.S_mo_467403.eval B t) ∧
      1 + -M⁻¹ * (OMA.S_mo_467403.eval B t * OMA.S_mo_467403.eval B t) ≤ ρ := by
    intro t ht
    have h1 : |OMA.S_mo_467403.eval B t| ≤ C1 := by
      simpa [Real.norm_eq_abs] using hC1 t ht
    have h2 : |OMA.S_mo_467403.eval B t0| ≤ |OMA.S_mo_467403.eval B t| :=
      isMinOn_iff.mp hmin t ht
    have h3 : OMA.S_mo_467403.eval B t * OMA.S_mo_467403.eval B t ≤ C1 ^ 2 := by
      nlinarith [abs_mul_abs_self (OMA.S_mo_467403.eval B t),
        abs_nonneg (OMA.S_mo_467403.eval B t)]
    have h4 : (OMA.S_mo_467403.eval B t0) ^ 2
        ≤ OMA.S_mo_467403.eval B t * OMA.S_mo_467403.eval B t := by
      nlinarith [abs_mul_abs_self (OMA.S_mo_467403.eval B t),
        abs_mul_abs_self (OMA.S_mo_467403.eval B t0), abs_nonneg (OMA.S_mo_467403.eval B t0),
        abs_nonneg (OMA.S_mo_467403.eval B t)]
    have h5 : M⁻¹ * (OMA.S_mo_467403.eval B t * OMA.S_mo_467403.eval B t) ≤ 1 := by
      rw [inv_mul_le_iff₀ hMpos]
      linarith
    refine ⟨by linarith, ?_⟩
    rw [hρ]
    nlinarith [mul_le_mul_of_nonneg_left h4 hMi.le]
  have hρ1 : ρ < 1 := by
    rw [hρ]
    have h : 0 < M⁻¹ * (OMA.S_mo_467403.eval B t0) ^ 2 := by positivity
    linarith
  have hρ0 : 0 ≤ ρ := le_trans (key t0 ht0).1 (key t0 ht0).2
  have hterms : OMA.S_mo_467403.terms A B M a b = fun k => ∫ t in a..b,
      M⁻¹ * (OMA.S_mo_467403.eval A t * OMA.S_mo_467403.eval B t)
        * (1 + -M⁻¹ * (OMA.S_mo_467403.eval B t * OMA.S_mo_467403.eval B t)) ^ k := by
    funext k
    exact OMA.Aux467403.terms_eq A B M a b k
  rw [hterms]
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => M⁻¹ * C2 * ρ ^ k)
  · intro n
    exact Continuous.aestronglyMeasurable ((continuous_const.mul (hcA.mul hcB)).mul
      ((continuous_const.add (continuous_const.mul (hcB.mul hcB))).pow n))
  · intro n
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    rw [Set.uIoc_of_le hab] at ht
    have ht' := Set.Ioc_subset_Icc_self ht
    obtain ⟨k1, k2⟩ := key t ht'
    have hc2 : |OMA.S_mo_467403.eval A t * OMA.S_mo_467403.eval B t| ≤ C2 := by
      simpa [Real.norm_eq_abs] using hC2 t ht'
    have hC2n : 0 ≤ C2 := le_trans (abs_nonneg _) hc2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg k1, abs_of_pos hMi]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc2 hMi.le) (pow_le_pow_left₀ k1 k2 n)
      (pow_nonneg k1 n) (mul_nonneg hMi.le hC2n)
  · exact Filter.Eventually.of_forall
      (fun t _ => (summable_geometric_of_lt_one hρ0 hρ1).mul_left _)
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall (fun t ht => ?_)
    rw [Set.uIoc_of_le hab] at ht
    have ht' := Set.Ioc_subset_Icc_self ht
    obtain ⟨k1, k2⟩ := key t ht'
    have hg := (hasSum_geometric_of_lt_one k1 (lt_of_le_of_lt k2 hρ1)).mul_left
      (M⁻¹ * (OMA.S_mo_467403.eval A t * OMA.S_mo_467403.eval B t))
    have hb := hB t ht'
    have e : OMA.S_mo_467403.eval A t / OMA.S_mo_467403.eval B t
        = M⁻¹ * (OMA.S_mo_467403.eval A t * OMA.S_mo_467403.eval B t)
          * (1 - (1 + -M⁻¹ * (OMA.S_mo_467403.eval B t * OMA.S_mo_467403.eval B t)))⁻¹ := by
      have e1 : 1 - (1 + -M⁻¹ * (OMA.S_mo_467403.eval B t * OMA.S_mo_467403.eval B t))
          = M⁻¹ * (OMA.S_mo_467403.eval B t * OMA.S_mo_467403.eval B t) := by ring
      rw [e1]
      field_simp
    rw [e]
    exact hg
