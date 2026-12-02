import OMAStatements.S_mo_377343
import Mathlib

namespace OMA.Aux377343

lemma pos_case (n : ℕ) (c x : Fin n → ℚ) (hx : ∀ i, x i = 0 ∨ x i = 1)
    (h : ∑ i, c i * x i = ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i) :
    (∀ i, 0 < c i → x i = 1) ∧ (∀ i, c i < 0 → x i = 0) := by
  have hsum : ∑ i, ((if 0 < c i then c i else 0) - c i * x i) = 0 := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_filter, sub_self]
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if 0 < c i then c i else 0) - c i * x i := by
    intro i _
    by_cases hc : 0 < c i
    · rw [if_pos hc]
      rcases hx i with h0 | h1
      · rw [h0]; linarith
      · rw [h1]; linarith
    · rw [if_neg hc]
      rcases hx i with h0 | h1
      · rw [h0]; linarith
      · rw [h1]; linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
  constructor
  · intro i hi
    have h2 := hz i (Finset.mem_univ i)
    rw [if_pos hi] at h2
    rcases hx i with h0 | h1
    · rw [h0] at h2; linarith
    · exact h1
  · intro i hi
    have h2 := hz i (Finset.mem_univ i)
    rw [if_neg (by linarith)] at h2
    rcases hx i with h0 | h1
    · exact h0
    · rw [h1] at h2; linarith

lemma neg_case (n : ℕ) (c x : Fin n → ℚ) (hx : ∀ i, x i = 0 ∨ x i = 1)
    (h : ∑ i, c i * x i = ∑ i ∈ Finset.univ.filter (fun i => c i < 0), c i) :
    (∀ i, c i < 0 → x i = 1) ∧ (∀ i, 0 < c i → x i = 0) := by
  have hsum : ∑ i, (c i * x i - (if c i < 0 then c i else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_filter, sub_self]
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ c i * x i - (if c i < 0 then c i else 0) := by
    intro i _
    by_cases hc : c i < 0
    · rw [if_pos hc]
      rcases hx i with h0 | h1
      · rw [h0]; linarith
      · rw [h1]; linarith
    · rw [if_neg hc]
      rcases hx i with h0 | h1
      · rw [h0]; linarith
      · rw [h1]; linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
  constructor
  · intro i hi
    have h2 := hz i (Finset.mem_univ i)
    rw [if_pos hi] at h2
    rcases hx i with h0 | h1
    · rw [h0] at h2; linarith
    · exact h1
  · intro i hi
    have h2 := hz i (Finset.mem_univ i)
    rw [if_neg (by linarith)] at h2
    rcases hx i with h0 | h1
    · exact h0
    · rw [h1] at h2; linarith

end OMA.Aux377343

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact OMA.Aux377343.pos_case n c x hx (hr.trans h)
  · intro h
    exact OMA.Aux377343.neg_case n c x hx (hr.trans h)
  · intro h0 hc i hi
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ c j * x j := by
      intro j _
      rcases hx j with h | h
      · rw [h]; linarith
      · rw [h]; linarith [hc j]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hr.trans h0) i (Finset.mem_univ i)
    rcases hx i with h | h
    · exact h
    · rw [h] at hz; linarith
  · intro h0 hc i hi
    have hs : ∑ j, (-(c j * x j)) = 0 := by
      rw [Finset.sum_neg_distrib, hr, h0, neg_zero]
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ -(c j * x j) := by
      intro j _
      rcases hx j with h | h
      · rw [h]; linarith
      · rw [h]; linarith [hc j]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs i (Finset.mem_univ i)
    rcases hx i with h | h
    · exact h
    · rw [h] at hz; linarith
