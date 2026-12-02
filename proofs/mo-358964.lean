import OMAStatements.S_mo_358964
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358964.main := by
  intro xf yf a ha hfoc x y
  have hA : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hB : 0 ≤ (x - xf) ^ 2 + (y - yf) ^ 2 := by positivity
  have h1 := Real.sq_sqrt hA
  have h2 := Real.sq_sqrt hB
  have h1n := Real.sqrt_nonneg (x ^ 2 + y ^ 2)
  have h2n := Real.sqrt_nonneg ((x - xf) ^ 2 + (y - yf) ^ 2)
  generalize Real.sqrt (x ^ 2 + y ^ 2) = d1 at *
  generalize Real.sqrt ((x - xf) ^ 2 + (y - yf) ^ 2) = d2 at *
  have hP : OMA.S_mo_358964.P xf yf x y a
      = -(((d1 + d2) ^ 2 - 4 * a ^ 2) * ((d1 - d2) ^ 2 - 4 * a ^ 2)) := by
    unfold OMA.S_mo_358964.P
    have e : ((d1 + d2) ^ 2 - 4 * a ^ 2) * ((d1 - d2) ^ 2 - 4 * a ^ 2)
        = (d1 ^ 2 + d2 ^ 2 - 4 * a ^ 2) ^ 2 - 4 * d1 ^ 2 * d2 ^ 2 := by ring
    rw [e, h1, h2]
    ring
  rw [hP]
  constructor
  · intro h
    have h3 : ((d1 + d2) ^ 2 - 4 * a ^ 2) * ((d1 - d2) ^ 2 - 4 * a ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · have h5 : (d1 + d2 - 2 * a) * (d1 + d2 + 2 * a) = 0 := by linear_combination h4
      rcases mul_eq_zero.mp h5 with h6 | h6
      · linarith
      · exfalso
        linarith
    · exfalso
      have hI : x * (x - xf) + y * (y - yf) ≤ d1 * d2 := by
        by_contra hcon
        rw [not_le] at hcon
        have hpos : 0 ≤ d1 * d2 := mul_nonneg h1n h2n
        have hsq : (d1 * d2) ^ 2 < (x * (x - xf) + y * (y - yf)) ^ 2 := by nlinarith
        have hcs : (x * (x - xf) + y * (y - yf)) ^ 2
            ≤ (x ^ 2 + y ^ 2) * ((x - xf) ^ 2 + (y - yf) ^ 2) := by
          nlinarith [sq_nonneg (x * (y - yf) - y * (x - xf))]
        have hAB : (d1 * d2) ^ 2 = (x ^ 2 + y ^ 2) * ((x - xf) ^ 2 + (y - yf) ^ 2) := by
          rw [mul_pow, h1, h2]
        linarith
      have hd : (d1 - d2) ^ 2 ≤ xf ^ 2 + yf ^ 2 := by
        have e : (d1 - d2) ^ 2 = d1 ^ 2 + d2 ^ 2 - 2 * (d1 * d2) := by ring
        rw [e, h1, h2]
        nlinarith
      linarith
  · intro h
    have h3 : (d1 + d2) ^ 2 - 4 * a ^ 2 = 0 := by
      rw [h]
      ring
    rw [h3]
    ring
