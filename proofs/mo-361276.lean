import OMAStatements.S_mo_361276
import Mathlib

namespace OMA.Aux361276

noncomputable def cseq (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | (k + 1) => (cseq b k + 1) / b

lemma cseq_nonneg (b : ℝ) (hb : 0 < b) : ∀ k, 0 ≤ cseq b k := by
  intro k
  induction k with
  | zero =>
    show (0 : ℝ) ≤ 0
    exact le_refl _
  | succ k ih =>
    show 0 ≤ (cseq b k + 1) / b
    positivity

lemma iter (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : ℝ) (hx : 0 < x) : ∀ k : ℕ,
    0 < (fun y : ℝ => (y / a) ^ (1 / b))^[k] x ∧
    Real.log ((fun y : ℝ => (y / a) ^ (1 / b))^[k] x)
      = -cseq b k * Real.log a + (1 / b) ^ k * Real.log x := by
  intro k
  have hb' : b ≠ 0 := hb.ne'
  induction k with
  | zero =>
    refine ⟨hx, ?_⟩
    show Real.log x = -(0 : ℝ) * Real.log a + (1 / b) ^ 0 * Real.log x
    simp
  | succ k ih =>
    obtain ⟨hpos, hlog⟩ := ih
    rw [Function.iterate_succ_apply']
    have hdiv : 0 < (fun y : ℝ => (y / a) ^ (1 / b))^[k] x / a := div_pos hpos ha
    refine ⟨Real.rpow_pos_of_pos hdiv _, ?_⟩
    show Real.log (((fun y : ℝ => (y / a) ^ (1 / b))^[k] x / a) ^ (1 / b))
      = -((cseq b k + 1) / b) * Real.log a + (1 / b) ^ (k + 1) * Real.log x
    rw [Real.log_rpow hdiv, Real.log_div hpos.ne' ha.ne', hlog]
    ring

end OMA.Aux361276

theorem OMA.solution : type_of% @OMA.S_mo_361276.main := by
  intro n hn
  have hcont : ContinuousOn (fun t : ℝ => t ^ (n + 1) - t ^ n - 1) (Set.Icc 1 2) :=
    (by fun_prop : Continuous fun t : ℝ => t ^ (n + 1) - t ^ n - 1).continuousOn
  have hivt := intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num) hcont
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hmem : (0 : ℝ) ∈ Set.Icc ((1 : ℝ) ^ (n + 1) - 1 ^ n - 1) ((2 : ℝ) ^ (n + 1) - 2 ^ n - 1) := by
    constructor
    · simp
    · have h0 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
      rw [h0]
      linarith
  obtain ⟨b, ⟨hb1, hb2⟩, hbeq⟩ := hivt hmem
  have hb0 : 0 < b := by linarith
  have hbeq' : b ^ (n + 1) - b ^ n - 1 = 0 := hbeq
  have hc0 : 0 ≤ OMA.Aux361276.cseq b n := OMA.Aux361276.cseq_nonneg b hb0 n
  refine ⟨Real.exp (-Real.log b / (1 + OMA.Aux361276.cseq b n)), b, Real.exp_pos _, hb0, hbeq',
    ?_, ?_, ?_⟩
  · intro x hx
    rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne', ← Real.rpow_mul hx.le,
      mul_one_div_cancel hb0.ne', Real.rpow_one]
  · intro y hy
    have hya : 0 ≤ y / Real.exp (-Real.log b / (1 + OMA.Aux361276.cseq b n)) :=
      (div_pos hy (Real.exp_pos _)).le
    rw [← Real.rpow_mul hya, one_div_mul_cancel hb0.ne', Real.rpow_one]
    field_simp
  · intro x hx
    have hd := (Real.hasDerivAt_rpow_const (p := b) (Or.inl hx.ne')).const_mul
      (Real.exp (-Real.log b / (1 + OMA.Aux361276.cseq b n)))
    refine hd.congr_deriv ?_
    obtain ⟨hpos, hlog⟩ := OMA.Aux361276.iter
      (Real.exp (-Real.log b / (1 + OMA.Aux361276.cseq b n))) b (Real.exp_pos _) hb0 x hx n
    have hxp : 0 < x ^ (b - 1) := Real.rpow_pos_of_pos hx (b - 1)
    have hLpos : 0 < Real.exp (-Real.log b / (1 + OMA.Aux361276.cseq b n)) * (b * x ^ (b - 1)) := by
      have he := Real.exp_pos (-Real.log b / (1 + OMA.Aux361276.cseq b n))
      positivity
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr hLpos) (Set.mem_Ioi.mpr hpos)
    rw [hlog, Real.log_mul (Real.exp_pos _).ne' (mul_pos hb0 hxp).ne',
      Real.log_mul hb0.ne' hxp.ne', Real.log_rpow hx, Real.log_exp]
    have hbn : b ^ n ≠ 0 := pow_ne_zero n hb0.ne'
    have hdn : (1 / b) ^ n = b - 1 := by
      rw [one_div_pow, div_eq_iff hbn]
      have hs : b ^ (n + 1) = b ^ n * b := pow_succ b n
      nlinarith [hbeq', hs]
    rw [hdn]
    have h1c : (1 + OMA.Aux361276.cseq b n) ≠ 0 := by positivity
    field_simp
    ring
