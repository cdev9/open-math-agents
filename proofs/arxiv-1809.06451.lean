import OMAStatements.S_arxiv_1809_06451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06451.main := by
  intro q hq
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hpos : ∀ k : ℝ, (q : ℝ) ≤ k → 0 < k ^ 2 - 2 * k + q - 1 := by
    intro k hk
    nlinarith [sq_nonneg (k - 1)]
  have key : ∀ k : ℝ, (q : ℝ) ≤ k → OMA.S_arxiv_1809_06451.target q k =
      ((q : ℝ) - 1) * k ^ 2 / (q * (k ^ 2 - 2 * k + q - 1)) := by
    intro k hk
    have hk0 : k ≠ 0 := ne_of_gt (by linarith)
    have hd : k ^ 2 - 2 * k + q - 1 ≠ 0 := (hpos k hk).ne'
    unfold OMA.S_arxiv_1809_06451.target
    have hd' : k - (k - q + 1) / k - 1 ≠ 0 := by
      have h : k - (k - q + 1) / k - 1 = (k ^ 2 - 2 * k + q - 1) / k := by
        field_simp
        ring
      rw [h]
      exact div_ne_zero hd hk0
    rw [div_eq_div_iff hd' (mul_ne_zero hq0 hd)]
    field_simp
    ring
  constructor
  · intro a ha b hb hab
    have ha' : (q : ℝ) ≤ a := ha
    have hb' : (q : ℝ) ≤ b := hb
    rw [key a ha', key b hb']
    have hposa : 0 < (q : ℝ) * (a ^ 2 - 2 * a + q - 1) := mul_pos (by linarith) (hpos a ha')
    have hposb : 0 < (q : ℝ) * (b ^ 2 - 2 * b + q - 1) := mul_pos (by linarith) (hpos b hb')
    rw [div_lt_div_iff₀ hposb hposa]
    have hfac : ((q : ℝ) - 1) * a ^ 2 * (q * (b ^ 2 - 2 * b + q - 1)) -
        ((q : ℝ) - 1) * b ^ 2 * (q * (a ^ 2 - 2 * a + q - 1)) =
        ((q : ℝ) - 1) * q * ((b - a) * (2 * a * b - (q - 1) * (a + b))) := by ring
    have h2 : 0 < 2 * a * b - ((q : ℝ) - 1) * (a + b) := by
      nlinarith [mul_pos (by linarith : (0 : ℝ) < a) (by linarith : (0 : ℝ) < b - (q - 1)),
        mul_pos (by linarith : (0 : ℝ) < b) (by linarith : (0 : ℝ) < a - (q - 1))]
    have h3 : 0 < ((q : ℝ) - 1) * q * ((b - a) * (2 * a * b - (q - 1) * (a + b))) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) h2)
    linarith
  · rw [key q le_rfl]
    have h1 : (q : ℝ) ^ 2 - q - 1 ≠ 0 := ne_of_gt (by nlinarith)
    have h3 : (q : ℝ) ^ 2 - 2 * q + q - 1 = q ^ 2 - q - 1 := by ring
    rw [h3, div_eq_iff (mul_ne_zero hq0 h1)]
    have h4 : 1 + 1 / ((q : ℝ) ^ 2 - q - 1) = ((q : ℝ) ^ 2 - q) / (q ^ 2 - q - 1) := by
      rw [eq_div_iff h1, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]
      ring
    rw [h4, div_mul_eq_mul_div, eq_div_iff h1]
    ring
