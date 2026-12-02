import OMAStatements.S_arxiv_2609_08431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_08431.main := by
  intro R _ A B h0 h1
  have h0' : PowerSeries.constantCoeff B = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h0
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, h0, h0', h1]
