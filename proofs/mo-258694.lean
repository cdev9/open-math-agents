import OMAStatements.S_mo_258694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258694.main := by
  rintro ⟨p, hp, h1, h2⟩
  have hx0 : (0 : ℝ) < (126 : ℝ) ^ (0.525 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hx40 : ((126 : ℝ) ^ (0.525 : ℝ)) ^ (40 : ℕ) = (126 : ℝ) ^ (21 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    norm_num
  have hlt : (126 : ℝ) ^ (0.525 : ℝ) < 13 := by
    by_contra hge
    push_neg at hge
    have h3 : (13 : ℝ) ^ (40 : ℕ) ≤ ((126 : ℝ) ^ (0.525 : ℝ)) ^ (40 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 40
    rw [hx40] at h3
    norm_num at h3
  have h4 : (113 : ℝ) < p := by linarith
  have h5 : 113 < p := by exact_mod_cast h4
  have h6 : p ≤ 126 := by exact_mod_cast h2
  interval_cases p <;> norm_num at hp
