import OMAStatements.S_mo_287506
import Mathlib

namespace OMA.Aux287506

open OMA.S_mo_287506 FormalMultilinearSeries

noncomputable def c (k : ℕ) : ℝ := (-1) ^ k / ((2 * k + 1 : ℕ) : ℝ)

noncomputable def Hs : ℝ → ℝ := ofScalarsSum (E := ℝ) c

theorem c_abs_le (k : ℕ) : ‖c k‖ ≤ 1 := by
  unfold c
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast]
  rw [div_le_one (by positivity)]
  norm_cast
  omega

theorem radius_pos : 0 < (ofScalars ℝ c).radius := by
  have h : ((1 : NNReal) : ENNReal) ≤ (ofScalars ℝ c).radius := by
    apply le_radius_of_bound _ 1
    intro n
    rw [ofScalars_norm]
    simpa using c_abs_le n
  exact lt_of_lt_of_le (by simp) h

theorem Hs_analytic : AnalyticAt ℝ Hs 0 :=
  ((ofScalars ℝ c).hasFPowerSeriesOnBall radius_pos).analyticAt

theorem Hs_zero : Hs 0 = 1 := by
  unfold Hs
  rw [ofScalarsSum_zero]
  simp [c]

theorem Hs_arctan (w : ℝ) (hw : |w| < 1) : Real.arctan w = w * Hs (w ^ 2) := by
  have h1 := Real.hasSum_arctan (x := w) (by rwa [Real.norm_eq_abs])
  have h2 : Hs (w ^ 2) = ∑' n, c n • (w ^ 2) ^ n := ofScalars_sum_eq c (w ^ 2)
  rw [h2, ← tsum_mul_left, ← h1.tsum_eq]
  congr 1
  funext n
  simp only [c, smul_eq_mul]
  rw [pow_succ, pow_mul]
  ring

theorem iter_tan (θ : ℝ) (j : ℕ) : doubleTangent^[j] (Real.tan θ) = Real.tan (2 ^ j * θ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    show 2 * Real.tan (2 ^ j * θ) / (1 - Real.tan (2 ^ j * θ) ^ 2) = Real.tan (2 ^ (j + 1) * θ)
    rw [← Real.tan_two_mul]
    congr 1
    ring

theorem abs_arctan_le (w : ℝ) : |Real.arctan w| ≤ |w| := by
  rcases le_total 0 w with h | h
  · have h1 : 0 ≤ Real.arctan w := Real.arctan_nonneg.2 h
    have h2 := Real.le_tan h1 (Real.arctan_lt_pi_div_two w)
    rw [Real.tan_arctan] at h2
    rw [abs_of_nonneg h1, abs_of_nonneg h]
    exact h2
  · have h0 : 0 ≤ -w := by linarith
    have h1 : 0 ≤ Real.arctan (-w) := Real.arctan_nonneg.2 h0
    have h2 := Real.le_tan h1 (Real.arctan_lt_pi_div_two (-w))
    rw [Real.tan_arctan, Real.arctan_neg] at h2
    rw [Real.arctan_neg] at h1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos h]
    exact h2

theorem theta_bound (x : ℝ) (n j : ℕ) :
    |2 ^ j * Real.arctan (x / 2 ^ n)| ≤ 2 ^ j * |x| / 2 ^ n := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)]
  have h := abs_arctan_le (x / 2 ^ n)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)] at h
  calc 2 ^ j * |Real.arctan (x / 2 ^ n)| ≤ 2 ^ j * (|x| / 2 ^ n) := by gcongr
    _ = 2 ^ j * |x| / 2 ^ n := by ring

theorem iter_eq (x : ℝ) (n j : ℕ) :
    doubleTangent^[j] (x / (2 : ℝ) ^ n) = Real.tan (2 ^ j * Real.arctan (x / 2 ^ n)) := by
  have h := iter_tan (Real.arctan (x / 2 ^ n)) j
  rw [Real.tan_arctan] at h
  exact h

theorem approx_eq (x : ℝ) (n : ℕ) :
    tangentApprox n x = Real.tan (2 ^ n * Real.arctan (x / 2 ^ n)) := by
  unfold tangentApprox
  exact iter_eq x n n

theorem part1 (x : ℝ) (hx : |x| < Real.pi / 2) (n j : ℕ) (hj : j < n) :
    0 < 1 - (doubleTangent^[j] (x / (2 : ℝ) ^ n)) ^ 2 := by
  have hθ := theta_bound x n j
  have hpow : (2 : ℝ) ^ (j + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hj
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hle : 2 ^ j * |x| / 2 ^ n ≤ |x| / 2 := by
    rw [div_le_div_iff₀ h2n (by norm_num)]
    have hps : (2 : ℝ) ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    nlinarith [abs_nonneg x]
  have hφ : |2 ^ j * Real.arctan (x / 2 ^ n)| < Real.pi / 4 := by linarith
  rw [abs_lt] at hφ
  rw [iter_eq]
  have hlt1 : Real.tan (2 ^ j * Real.arctan (x / 2 ^ n)) < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hφ.2
  have hgt1 : -1 < Real.tan (2 ^ j * Real.arctan (x / 2 ^ n)) := by
    have hm : Real.tan (-(Real.pi / 4)) = -1 := by rw [Real.tan_neg, Real.tan_pi_div_four]
    rw [← hm]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hφ.1
  nlinarith [mul_pos (sub_pos.2 hlt1) (show (0 : ℝ) < 1 + Real.tan (2 ^ j * Real.arctan (x / 2 ^ n)) by linarith)]

theorem part2 (x : ℝ) (hx : |x| < Real.pi / 2) (n : ℕ) :
    (2 : ℝ) ^ n * Real.tan (Real.arctan (tangentApprox n x) / 2 ^ n) = x := by
  have hθ := theta_bound x n n
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hle : 2 ^ n * |x| / 2 ^ n = |x| := by field_simp
  rw [hle] at hθ
  have hφ : |2 ^ n * Real.arctan (x / 2 ^ n)| < Real.pi / 2 := lt_of_le_of_lt hθ hx
  rw [abs_lt] at hφ
  rw [approx_eq, Real.arctan_tan hφ.1 hφ.2, mul_div_cancel_left₀ _ h2n.ne', Real.tan_arctan]
  field_simp

theorem e_analytic (x : ℝ) (hx : |x| < Real.pi / 2) :
    AnalyticAt ℝ (fun t : ℝ => Real.tan x - Real.tan (x * Hs (x ^ 2 * t))) 0 := by
  have h1 : AnalyticAt ℝ (fun t : ℝ => x ^ 2 * t) 0 := analyticAt_const.mul analyticAt_id
  have h2 : AnalyticAt ℝ Hs (x ^ 2 * 0) := by
    rw [mul_zero]
    exact Hs_analytic
  have h3 : AnalyticAt ℝ (fun t : ℝ => Hs (x ^ 2 * t)) 0 :=
    AnalyticAt.comp (g := Hs) (f := fun t : ℝ => x ^ 2 * t) h2 h1
  have h4 : AnalyticAt ℝ (fun t : ℝ => x * Hs (x ^ 2 * t)) 0 := analyticAt_const.mul h3
  have hcos : Real.cos x ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hx).1], (abs_lt.1 hx).2⟩).ne'
  have h5 : AnalyticAt ℝ Real.tan (x * Hs (x ^ 2 * 0)) := by
    rw [mul_zero, Hs_zero, mul_one]
    exact (Real.contDiffAt_tan.2 hcos).analyticAt
  have h6 : AnalyticAt ℝ (fun t : ℝ => Real.tan (x * Hs (x ^ 2 * t))) 0 :=
    AnalyticAt.comp (g := Real.tan) (f := fun t : ℝ => x * Hs (x ^ 2 * t)) h5 h4
  exact analyticAt_const.sub h6

theorem part3 (x : ℝ) (hx : |x| < Real.pi / 2) (n : ℕ) (hn : 1 ≤ n) :
    Real.tan x = tangentApprox n x
      + (Real.tan x - Real.tan (x * Hs (x ^ 2 * (1 / 4 : ℝ) ^ n))) := by
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h2n' : (0 : ℝ) < 2 ^ n := by positivity
  have hw : |x / 2 ^ n| < 1 := by
    rw [abs_div, abs_of_pos h2n', div_lt_one h2n']
    have hpi := Real.pi_le_four
    linarith
  have h1 := Hs_arctan (x / 2 ^ n) hw
  have h4 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h3 : (x / 2 ^ n) ^ 2 = x ^ 2 * (1 / 4 : ℝ) ^ n := by
    rw [div_pow, h4, one_div, inv_pow, div_eq_mul_inv]
  rw [h3] at h1
  have h5 : x * Hs (x ^ 2 * (1 / 4 : ℝ) ^ n) = 2 ^ n * Real.arctan (x / 2 ^ n) := by
    rw [h1]
    field_simp
  rw [h5, approx_eq]
  ring

end OMA.Aux287506

open OMA.Aux287506 in
theorem OMA.solution : type_of% @OMA.S_mo_287506.main := by
  intro x hx
  refine ⟨fun n j hj => part1 x hx n j hj, fun n => part2 x hx n,
    ⟨fun t => Real.tan x - Real.tan (x * Hs (x ^ 2 * t)), e_analytic x hx, by simp [Hs_zero], ?_⟩⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact part3 x hx n hn
