import OMAStatements.S_mo_319399
import Mathlib

namespace OMA.Aux319399

open Set MeasureTheory

lemma h14 : ∫ s in (1 : ℝ)..4, (s - 1) * (s - 3) = 0 := by
  have hd : ∀ x ∈ Set.uIcc (1 : ℝ) 4,
      HasDerivAt (fun s : ℝ => (s - 1) ^ 2 * (s - 4) / 3) ((x - 1) * (x - 3)) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => (s - 1) ^ 2) (2 * (x - 1)) x := by
      have h0 : HasDerivAt (fun s : ℝ => s - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have := h0.fun_pow 2
      simpa using this
    have h2 : HasDerivAt (fun s : ℝ => s - 4) 1 x := (hasDerivAt_id x).sub_const 4
    have h3 := (h1.fun_mul h2).div_const 3
    have e : (x - 1) * (x - 3) = (2 * (x - 1) * (x - 4) + (x - 1) ^ 2 * 1) / 3 := by ring
    rw [e]
    exact h3
  have hint : IntervalIntegrable (fun x : ℝ => (x - 1) * (x - 3)) volume 1 4 :=
    (by fun_prop : Continuous fun x : ℝ => (x - 1) * (x - 3)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  norm_num

def g (s : ℝ) : ℝ := (max s 1 - 1) * (max s 1 - 3)

lemma g_cont : Continuous g := by
  unfold g
  fun_prop

lemma g_int : ∫ s in (0 : ℝ)..4, (1 : ℝ) * g s = 0 := by
  simp only [one_mul]
  have hi01 : IntervalIntegrable g volume 0 1 := g_cont.intervalIntegrable _ _
  have hi14 : IntervalIntegrable g volume 1 4 := g_cont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi01 hi14]
  have e1 : ∫ s in (0 : ℝ)..1, g s = ∫ s in (0 : ℝ)..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by norm_num)] at hs
    simp only [g]
    rw [max_eq_right hs.2]
    ring
  have e2 : ∫ s in (1 : ℝ)..4, g s = ∫ s in (1 : ℝ)..4, (s - 1) * (s - 3) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by norm_num)] at hs
    simp only [g]
    rw [max_eq_left hs.1]
  rw [e1, e2, h14]
  simp

end OMA.Aux319399

theorem OMA.solution : type_of% @OMA.S_mo_319399.main := by
  constructor
  · intro K f lam hint
    have key : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∫ s in (0 : ℝ)..4, K s x * f s
        = (∫ s in (0 : ℝ)..1, K s x * f s) + ∫ s in (1 : ℝ)..4, K s x * f s := by
      intro x hx
      have h := hint x hx
      have h01 : IntervalIntegrable (fun s => K s x * f s) MeasureTheory.volume 0 1 := by
        apply h.mono_set
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc (by norm_num) (by norm_num)
      have h14 : IntervalIntegrable (fun s => K s x * f s) MeasureTheory.volume 1 4 := by
        apply h.mono_set
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc (by norm_num) (by norm_num)
      exact (intervalIntegral.integral_add_adjacent_intervals h01 h14).symm
    constructor
    · intro h x hx
      have h1 := h x hx
      rw [key x hx] at h1
      linarith
    · intro h x hx
      rw [key x hx]
      have h1 := h x hx
      linarith
  · refine ⟨OMA.Aux319399.g, OMA.Aux319399.g_cont, ?_, ?_⟩
    · simp only [OMA.Aux319399.g]
      rw [max_eq_left (by norm_num : (1 : ℝ) ≤ 2)]
      norm_num
    · intro lam x hx
      rw [OMA.Aux319399.g_int]
      simp only [OMA.Aux319399.g]
      rw [max_eq_right hx.2.le]
      ring
