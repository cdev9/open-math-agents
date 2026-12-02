import OMAStatements.S_arxiv_2105_08580
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_08580.main := by
  have h1 : OMA.S_arxiv_2105_08580.H 3 ![[2], [1], [1, 1]] ![0, 1, 2]
      = {-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} := by decide
  have h2 : OMA.S_arxiv_2105_08580.H 2 ![[3, 1], [2, 1, 1]] ![0, 2]
      = {-2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5} := by decide
  have hb : ∀ x ∈ ({-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} : Multiset ℤ),
      -3 ≤ x ∧ x ≤ 3 ∧ x ≠ 0 := by decide
  refine ⟨h1, ?_, ?_, ?_, ?_, h2, ?_, ?_⟩
  · rw [h1]
    decide
  · rw [h1]
    decide
  · rw [h1]
    decide
  · intro e he
    rw [h1, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro a ha hd
    obtain ⟨hl, hu, hnz⟩ := hb a ha
    have habs : |a| < e := by
      rw [abs_lt]
      constructor <;> omega
    exact hnz (Int.eq_zero_of_abs_lt_dvd hd habs)
  · rw [h2]
    decide
  · rw [h2]
    decide
