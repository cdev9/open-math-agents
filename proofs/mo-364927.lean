import OMAStatements.S_mo_364927
import Mathlib

open scoped NumberField

theorem OMA.solution : type_of% @OMA.S_mo_364927.main := by
  intro K _ _ a
  constructor
  · intro hp
    by_cases ha : a = 0
    · left
      exact ha
    · right
      refine ⟨Ideal.span {a}, hp, ?_, Ideal.mem_span_singleton_self a, ?_⟩
      · rwa [Ne, Ideal.span_singleton_eq_bot]
      · rw [Ideal.absNorm_span_singleton]
  · rintro (ha | ⟨P, hP, hPbot, haP, hnorm⟩)
    · subst ha
      rw [Ideal.span_singleton_eq_bot.mpr rfl]
      exact Ideal.bot_prime
    · have hle : Ideal.span {a} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr haP
      obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr hle
      have h1 : Ideal.absNorm (Ideal.span {a}) = Ideal.absNorm P * Ideal.absNorm Q := by
        rw [hQ, map_mul]
      rw [Ideal.absNorm_span_singleton, hnorm] at h1
      have h2 : Ideal.absNorm P ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have h3 : Ideal.absNorm Q = 1 := by
        have h4 : Ideal.absNorm P * 1 = Ideal.absNorm P * Ideal.absNorm Q := by
          rw [mul_one]
          exact h1
        exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h2) h4).symm
      rw [Ideal.absNorm_eq_one_iff] at h3
      rw [hQ, h3, Ideal.mul_top]
      exact hP
