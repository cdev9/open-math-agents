import OMAStatements.S_mo_374511
import Mathlib

open Filter Topology

namespace OMA.Aux374511

lemma prod1 (n : ℕ) : ∏ i ∈ Finset.range n, ((1 : ℝ) + (i : ℝ)) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

lemma prod2 (n : ℕ) : ∏ i ∈ Finset.range n, ((2 : ℝ) + (i : ℝ)) = ((n + 1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]
    push_cast
    ring

lemma M_eq (x : ℝ) (hx : x ≠ 0) : OMA.S_mo_374511.M 1 2 x = (Real.exp x - 1) / x := by
  unfold OMA.S_mo_374511.M
  have hterm : ∀ n : ℕ, (∏ i ∈ Finset.range n, ((1 : ℝ) + (i : ℝ))) /
      (∏ i ∈ Finset.range n, ((2 : ℝ) + (i : ℝ))) * x ^ n / (n.factorial : ℝ) =
      x ^ (n + 1) / ((n + 1).factorial : ℝ) / x := by
    intro n
    rw [prod1, prod2, Nat.factorial_succ]
    have h1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  simp only [hterm]
  have h0 : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h1 := (hasSum_nat_add_iff' 1).mpr h0
  have e : (∑ i ∈ Finset.range 1, x ^ i / (i.factorial : ℝ)) = 1 := by simp
  rw [e] at h1
  exact (h1.div_const x).tsum_eq

lemma key (x : ℝ) (hx : x ≠ 0) :
    OMA.S_mo_374511.M 1 2 x /
      (Real.exp x * x ^ ((1 : ℝ) - 2) * (Real.Gamma 2 / Real.Gamma 1)) = 1 - Real.exp (-x) := by
  rw [M_eq x hx, Real.Gamma_two, Real.Gamma_one, show ((1 : ℝ) - 2) = -1 by norm_num,
    Real.rpow_neg_one, Real.exp_neg]
  have he : Real.exp x ≠ 0 := Real.exp_ne_zero x
  field_simp

end OMA.Aux374511

theorem OMA.solution : type_of% @OMA.S_mo_374511.main := by
  have hbot : Tendsto (fun x : ℝ => OMA.S_mo_374511.M 1 2 x /
      (Real.exp x * x ^ ((1 : ℝ) - 2) * (Real.Gamma 2 / Real.Gamma 1))) atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_ tendsto_id
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    rw [OMA.Aux374511.key x hx.ne]
    have h := Real.add_one_le_exp (-x)
    show 1 - Real.exp (-x) ≤ x
    linarith
  refine ⟨?_, hbot, ?_⟩
  · have h1 : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) atTop (𝓝 (1 - 0)) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (OMA.Aux374511.key x hx.ne').symm
  · intro h
    have hle : (atBot : Filter ℝ) ≤ cocompact ℝ := by
      rw [cocompact_eq_atBot_atTop]
      exact le_sup_left
    exact not_tendsto_nhds_of_tendsto_atBot hbot 1 (h.mono_left hle)
