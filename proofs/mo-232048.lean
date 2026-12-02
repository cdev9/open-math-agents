import OMAStatements.S_mo_232048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have h : (PowerSeries.X : PowerSeries ℂ) ^ 2 = y ^ 3 := sub_eq_zero.mp hy
  have h1 := congrArg PowerSeries.order h
  rw [PowerSeries.order_X_pow, PowerSeries.order_pow] at h1
  by_cases htop : y.order = ⊤
  · rw [htop] at h1
    simp at h1
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk] at h1
    have h2 : ((2 : ℕ) : ℕ∞) = ((3 * k : ℕ) : ℕ∞) := by
      rw [h1]
      push_cast
      simp [nsmul_eq_mul]
    have h3 : (2 : ℕ) = 3 * k := by exact_mod_cast h2
    omega
