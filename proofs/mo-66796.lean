import OMAStatements.S_mo_66796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q hα hβ hγ hu hQ h1 h2 hq1 hqQ h3 h4
  by_contra hlt
  rw [ge_iff_le, not_le] at hlt
  have hA : 0 ≤ A := le_trans (abs_nonneg _) hu
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by linarith
  have hq0' : (q : ℝ) ≠ 0 := hq0.ne'
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hβ' : 0 < |β| := abs_pos.mpr hβ
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((u : ℝ) * α + (v : ℝ) * β + γ) / β := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ e1 : ℝ, e1 = θ₁ - α / β := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e2 : ℝ, e2 = θ₂ - γ / β := ⟨_, rfl⟩
  obtain ⟨e3, he3⟩ : ∃ e3 : ℝ, e3 = θ₁ - (p : ℝ) / q := ⟨_, rfl⟩
  rw [← he1] at h1
  rw [← he2] at h2
  rw [← he3] at h3
  have hXlt : |X| < 1 / Q ^ 2 := by
    rw [hX, abs_div, div_lt_iff₀ hβ']
    calc |(u : ℝ) * α + (v : ℝ) * β + γ| < |β| / Q ^ 2 := hlt
      _ = 1 / Q ^ 2 * |β| := by ring
  have hT : (q : ℝ) * θ₂ - ((-(u * p + (q : ℤ) * v) : ℤ) : ℝ) =
      q * (X + u * e1 + e2) - u * (q * e3) := by
    push_cast
    rw [hX, he1, he2, he3]
    field_simp
    ring
  have hround : |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)| ≤
      |(q : ℝ) * θ₂ - ((-(u * p + (q : ℤ) * v) : ℤ) : ℝ)| := round_le _ _
  rw [hT] at hround
  have hb1 : |(u : ℝ) * e1| ≤ A * (1 / (100 * Q ^ 2)) := by
    rw [abs_mul]
    exact mul_le_mul hu h1.le (abs_nonneg _) hA
  have hb3 : |(u : ℝ) * (q * e3)| ≤ A * (1 / q) := by
    rw [abs_mul]
    apply mul_le_mul hu _ (abs_nonneg _) hA
    rw [abs_mul, abs_of_pos hq0]
    have h5 : (q : ℝ) * |e3| < q * (1 / (q : ℝ) ^ 2) := mul_lt_mul_of_pos_left h3 hq0
    have h6 : (q : ℝ) * (1 / (q : ℝ) ^ 2) = 1 / q := by
      field_simp
    linarith
  have hT2 : |(q : ℝ) * (X + u * e1 + e2) - u * (q * e3)| ≤
      q * (|X| + |(u : ℝ) * e1| + |e2|) + |(u : ℝ) * (q * e3)| := by
    have h7 := abs_sub ((q : ℝ) * (X + u * e1 + e2)) ((u : ℝ) * (q * e3))
    rw [abs_mul, abs_of_pos hq0] at h7
    have h8 := abs_add_three X ((u : ℝ) * e1) e2
    have h9 := mul_le_mul_of_nonneg_left h8 hq0.le
    linarith
  have hs : (q : ℝ) ^ 2 * (1 / Q ^ 2) ≤ 1 := by
    rw [mul_one_div, div_le_one hQ2]
    exact pow_le_pow_left₀ hq0.le hqQ 2
  have i1 : |X| + |(u : ℝ) * e1| + |e2| < (1 / Q ^ 2) * (2 + A / 100) := by
    have h10 : A * (1 / (100 * Q ^ 2)) = (1 / Q ^ 2) * (A / 100) := by ring
    linarith
  have i2 : (q : ℝ) * (q * (|X| + |(u : ℝ) * e1| + |e2|)) <
      q * (q * ((1 / Q ^ 2) * (2 + A / 100))) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left i1 hq0) hq0
  have i3 : (q : ℝ) * |(u : ℝ) * (q * e3)| ≤ q * (A * (1 / q)) :=
    mul_le_mul_of_nonneg_left hb3 hq0.le
  have i4 : (q : ℝ) * (A * (1 / q)) = A := by
    field_simp
  have e5 : (q : ℝ) * (q * ((1 / Q ^ 2) * (2 + A / 100))) =
      (q : ℝ) ^ 2 * (1 / Q ^ 2) * (2 + A / 100) := by ring
  have f1 : (q : ℝ) * |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)| ≤
      q * (q * (|X| + |(u : ℝ) * e1| + |e2|) + |(u : ℝ) * (q * e3)|) :=
    mul_le_mul_of_nonneg_left (hround.trans hT2) hq0.le
  have f2 : (q : ℝ) ^ 2 * (1 / Q ^ 2) * (2 + A / 100) ≤ 1 * (2 + A / 100) :=
    mul_le_mul_of_nonneg_right hs (by linarith)
  have f3 : (q : ℝ) * (q * (|X| + |(u : ℝ) * e1| + |e2|) + |(u : ℝ) * (q * e3)|) =
      q * (q * (|X| + |(u : ℝ) * e1| + |e2|)) + q * |(u : ℝ) * (q * e3)| := by ring
  have h4' : 1.01 * A + 2 ≤ (q : ℝ) * |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)| := h4
  norm_num at h4'
  linarith
