import OMAStatements.S_mo_424659
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_424659.main := by
  intro N hN
  intro S a γ p q hγ hγS hγp hpa hγq hq r hr0 hrec
  intro F D
  have hN' : (2 : ℝ) < N := by exact_mod_cast hN
  have hS : S = 2 * (N : ℝ) / ((N : ℝ) - 2) := rfl
  have ha : a = S / 2 := rfl
  have hF : F = a * (q - 2) / (a - 1) := rfl
  have hD : D = S - F := rfl
  have hSgt : 2 < S := by
    rw [hS, lt_div_iff₀ (by linarith : (0 : ℝ) < (N : ℝ) - 2)]
    linarith
  have hS2 : S = 2 * a := by rw [ha]; ring
  have ha1 : 1 < a := by rw [ha]; linarith
  have ha0 : a ≠ 0 := ne_of_gt (by linarith)
  have ha1' : a - 1 ≠ 0 := ne_of_gt (by linarith)
  have hqS : q < S := lt_of_lt_of_le hq (min_le_right _ _)
  have hF' : F * (a - 1) = a * (q - 2) := by
    rw [hF]
    exact div_mul_cancel₀ _ ha1'
  have hDpos : 0 < D := by
    have h1 : 0 < a * (S - q) := mul_pos (by linarith) (by linarith)
    have h2 : 0 < D * (a - 1) := by
      have h3 : D * (a - 1) = a * (S - q) := by
        rw [hD]
        linear_combination (-1 : ℝ) * hF' + (a - 1) * hS2
      rw [h3]
      exact h1
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith
  have hgeom : ∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ (i + 1)) = a * (a ^ k - 1) / (a - 1) := by
    intro k
    have h1 : (∑ i ∈ Finset.range k, a ^ (i + 1)) = a * ∑ i ∈ Finset.range k, a ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, geom_sum_eq (ne_of_gt ha1) k]
    ring
  have hr : ∀ k, r k = F + a ^ k * D := by
    intro k
    induction k with
    | zero =>
      rw [hr0, hD]
      ring
    | succ k ih =>
      rw [hrec, ih, pow_succ]
      linear_combination hF'
  have hu : Tendsto (fun k : ℕ => (a⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith))
      (inv_lt_one_of_one_lt₀ ha1)
  have hden0 : F * 0 + D ≠ 0 := by
    rw [mul_zero, zero_add]
    exact hDpos.ne'
  have hlim1 : Tendsto (fun k : ℕ => a / (a - 1) * (1 - (a⁻¹) ^ k) / (F * (a⁻¹) ^ k + D)) atTop
      (𝓝 (a / (a - 1) * (1 - 0) / (F * 0 + D))) :=
    ((tendsto_const_nhds.sub hu).const_mul (a / (a - 1))).div
      ((hu.const_mul F).add tendsto_const_nhds) hden0
  have hlim2 : Tendsto (fun k : ℕ => S / (F * (a⁻¹) ^ k + D)) atTop
      (𝓝 (S / (F * 0 + D))) :=
    tendsto_const_nhds.div ((hu.const_mul F).add tendsto_const_nhds) hden0
  have hval1 : a / (a - 1) * (1 - 0) / (F * 0 + D) = a / ((a - 1) * D) := by
    rw [sub_zero, mul_zero, zero_add, mul_one, div_div]
  have hval2 : S / (F * 0 + D) = S / D := by
    rw [mul_zero, zero_add]
  rw [hval1] at hlim1
  rw [hval2] at hlim2
  have e1 : ∀ k : ℕ, a ^ k * (a⁻¹) ^ k = 1 := by
    intro k
    rw [← mul_pow, mul_inv_cancel₀ ha0, one_pow]
  have hden : ∀ k : ℕ, F + a ^ k * D = a ^ k * (F * (a⁻¹) ^ k + D) := by
    intro k
    linear_combination (-F) * e1 k
  refine ⟨hDpos, hgeom, ?_, ?_⟩
  · refine hlim1.congr (fun k => ?_)
    have hak : a ^ k ≠ 0 := pow_ne_zero _ ha0
    have hnum : a * (a ^ k - 1) / (a - 1) = a ^ k * (a / (a - 1) * (1 - (a⁻¹) ^ k)) := by
      linear_combination (a / (a - 1)) * e1 k
    rw [hgeom k, hr k, hnum, hden k, mul_div_mul_left _ _ hak]
  · refine hlim2.congr (fun k => ?_)
    have hak : a ^ k ≠ 0 := pow_ne_zero _ ha0
    rw [hr0, hr k, hden k, mul_div_mul_left _ _ hak]
