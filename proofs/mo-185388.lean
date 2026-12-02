import OMAStatements.S_mo_185388
import Mathlib

open OMA.S_mo_185388 in
theorem OMA.solution : type_of% @OMA.S_mo_185388.main := by
  constructor
  · intro t
    have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := ((Real.hasDerivAt_cos t).add h2.cos).add_const 1
      exact h.congr_deriv (by simp only [x1]; ring)
    · have h := (Real.hasDerivAt_sin t).add h2.sin
      exact h.congr_deriv (by simp only [y1]; ring)
    · have h := ((Real.hasDerivAt_sin t).neg).sub (h2.sin.const_mul 2)
      exact h.congr_deriv (by simp only [x2]; ring)
    · have h := (Real.hasDerivAt_cos t).add (h2.cos.const_mul 2)
      exact h.congr_deriv (by simp only [y2]; ring)
  · intro t
    have hN : x1 t ^ 2 + y1 t ^ 2 = 5 + 4 * Real.cos t := by
      simp only [x1, y1]
      rw [Real.sin_two_mul, Real.cos_two_mul]
      linear_combination (1 + 4 * Real.cos t) ^ 2 * Real.sin_sq_add_cos_sq t
    have hM : x1 t * y2 t - x2 t * y1 t = 9 + 6 * Real.cos t := by
      simp only [x1, y1, x2, y2]
      rw [Real.sin_two_mul, Real.cos_two_mul]
      linear_combination (1 + 4 * Real.cos t) * (1 + 8 * Real.cos t) * Real.sin_sq_add_cos_sq t
    have hc1 := Real.neg_one_le_cos t
    have hNpos : 0 < 5 + 4 * Real.cos t := by linarith
    have hMpos : 0 < 9 + 6 * Real.cos t := by linarith
    have h32 : (5 + 4 * Real.cos t) ^ (3 / 2 : ℝ) =
        (5 + 4 * Real.cos t) * Real.sqrt (5 + 4 * Real.cos t) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hNpos,
        Real.rpow_one]
    have hs : 0 < Real.sqrt (5 + 4 * Real.cos t) := Real.sqrt_pos.mpr hNpos
    rw [hN, hM, abs_of_pos hMpos, h32, div_eq_iff hMpos.ne']
    constructor
    · intro h
      have h' : (2 * (5 + 4 * Real.cos t) - (9 + 6 * Real.cos t)) *
          Real.sqrt (5 + 4 * Real.cos t) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h' with h1 | h1
      · linarith
      · exact absurd h1 hs.ne'
    · intro hc
      rw [hc]
      ring
