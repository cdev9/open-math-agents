import OMAStatements.S_arxiv_2402_00158
import Mathlib

namespace OMA.Aux240200158

open MvPolynomial OMA.S_arxiv_2402_00158

lemma half_mem (I : Ideal (MvPolynomial (Fin 2) ℂ)) (z : MvPolynomial (Fin 2) ℂ)
    (h : 2 * z ∈ I) : z ∈ I := by
  have e : z = C (1 / 2 : ℂ) * (2 * z) := by
    have h2 : (C (1 / 2 : ℂ) : MvPolynomial (Fin 2) ℂ) * 2 = 1 := by
      rw [show (2 : MvPolynomial (Fin 2) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]
      norm_num
    rw [← mul_assoc, h2, one_mul]
  rw [e]
  exact I.mul_mem_left _ h

lemma mem3 (a b c c1 c2 c3 z : MvPolynomial (Fin 2) ℂ) (h : z = c1 * a + c2 * b + c3 * c) :
    z ∈ Ideal.span ({a, b, c} : Set (MvPolynomial (Fin 2) ℂ)) := by
  rw [h]
  refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

lemma count (n : ℕ) (hn : 1 ≤ n) : (standardMonomials n).ncard = 8 * n - 1 := by
  have hset : standardMonomials n =
      ((({0} : Finset ℕ) ×ˢ Finset.range (2 * n + 2)) ∪
        ((({1} : Finset ℕ) ×ˢ Finset.range (2 * n + 1)) ∪
          (Finset.Ico 2 (2 * n) ×ˢ Finset.range 2)) : Finset (ℕ × ℕ)) := by
    ext ⟨a, b⟩
    simp only [standardMonomials, Set.mem_setOf_eq, Finset.coe_union, Finset.coe_product,
      Set.mem_union, Set.mem_prod, Finset.mem_coe, Finset.mem_singleton, Finset.mem_range,
      Finset.mem_Ico]
    omega
  rw [hset, Set.ncard_coe_finset]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Finset.card_singleton, Finset.card_range, Nat.card_Ico]
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
      Finset.mem_Ico] at h1 h2
    omega

end OMA.Aux240200158

open MvPolynomial OMA.S_arxiv_2402_00158 OMA.Aux240200158 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00158.main := by
  intro n hn
  refine ⟨?_, ?_, count n hn⟩
  · intro heven
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := by
      obtain ⟨m, hm⟩ := heven
      exact ⟨n - 2, by omega⟩
    unfold Ieven φ₁ φ₂ φ₃
    constructor
    · apply mem3 _ _ _ (-x ^ (2 * k + 2) + 2 * x ^ k * y ^ (k + 2)) (y ^ 2) 0
      ring
    · apply half_mem
      apply mem3 _ _ _ (2 * x ^ (k + 1) * y ^ (k + 1)) (x * y) (-1)
      ring
  · intro hodd
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    unfold Iodd φ₁ φ₂ φ₃
    constructor
    · apply mem3 _ _ _ (x ^ (2 * k)) (-y ^ 2) 0
      ring
    · apply half_mem
      apply mem3 _ _ _ (2 * x ^ k * y ^ k) (-(x * y)) 1
      ring
