import OMAStatements.S_arxiv_2409_02338
import Mathlib

namespace OMA.Aux240902338

lemma red (r : ℂ) (N m : ℕ) (h : r ^ N = 1) : r ^ m = r ^ (m % N) := by
  conv_lhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul, h, one_pow, one_mul]

lemma root_rel (s r r' : ℂ) (h1 : r + r' = s) (h2 : r * r' = 1) :
    r ^ 2 = s * r - 1 ∧ r' ^ 2 = s * r' - 1 := by
  constructor
  · linear_combination r * h1 - h2
  · linear_combination r' * h1 - h2

lemma ne (s r r' : ℂ) (h1 : r + r' = s) (h2 : r * r' = 1) (hs : s ^ 2 ≠ 4) : r - r' ≠ 0 := by
  intro h
  apply hs
  subst h1
  linear_combination (r - r') * h + 4 * h2

lemma P1 (s r : ℂ) (hs : s ^ 2 = 1) (h2 : r ^ 2 = s * r - 1) :
    r ^ 3 = -s ∧ r ^ 5 = s - r ∧ r ^ 6 = 1 := by
  have h3 : r ^ 3 = -s := by linear_combination (r + s) * h2 + r * hs
  have h5 : r ^ 5 = s - r := by linear_combination r ^ 2 * h3 - s * h2 - r * hs
  have h6 : r ^ 6 = 1 := by linear_combination (r ^ 3 - s) * h3 + hs
  exact ⟨h3, h5, h6⟩

lemma P2 (s r : ℂ) (hs : s ^ 2 = 2) (h2 : r ^ 2 = s * r - 1) :
    r ^ 3 = r - s ∧ r ^ 5 = -r ∧ r ^ 7 = s - r ∧ r ^ 8 = 1 := by
  have h3 : r ^ 3 = r - s := by linear_combination (r + s) * h2 + r * hs
  have h4 : r ^ 4 = -1 := by linear_combination r * h3 + h2
  have h5 : r ^ 5 = -r := by linear_combination r * h4
  have h7 : r ^ 7 = s - r := by linear_combination r ^ 4 * h3 + (r - s) * h4
  have h8 : r ^ 8 = 1 := by linear_combination (r ^ 4 - 1) * h4
  exact ⟨h3, h5, h7, h8⟩

lemma P3 (s r : ℂ) (hs : s ^ 2 = 3) (h2 : r ^ 2 = s * r - 1) :
    r ^ 3 = 2 * r - s ∧ r ^ 5 = r - s ∧ r ^ 7 = -r ∧ r ^ 9 = s - 2 * r ∧ r ^ 11 = s - r
      ∧ r ^ 12 = 1 := by
  have h3 : r ^ 3 = 2 * r - s := by linear_combination (r + s) * h2 + r * hs
  have h5 : r ^ 5 = r - s := by linear_combination r ^ 2 * h3 + (2 * r - s + 2 * s) * h2 + r * hs
  have h6 : r ^ 6 = -1 := by linear_combination r * h5 + h2
  have h7 : r ^ 7 = -r := by linear_combination r * h6
  have h9 : r ^ 9 = s - 2 * r := by linear_combination r ^ 6 * h3 + (2 * r - s) * h6
  have h11 : r ^ 11 = s - r := by linear_combination r ^ 6 * h5 + (r - s) * h6
  have h12 : r ^ 12 = 1 := by linear_combination (r ^ 6 - 1) * h6
  exact ⟨h3, h5, h7, h9, h11, h12⟩

end OMA.Aux240902338

open OMA.Aux240902338 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02338.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hev s hs r r' h1 h2
    have hs2 : s ^ 2 = 1 := by
      rcases hs with rfl | rfl <;> norm_num
    have hne : r - r' ≠ 0 := ne s r r' h1 h2 (by rw [hs2]; norm_num)
    obtain ⟨hr, hr'⟩ := root_rel s r r' h1 h2
    obtain ⟨a3, a5, a6⟩ := P1 s r hs2 hr
    obtain ⟨b3, b5, b6⟩ := P1 s r' hs2 hr'
    rw [div_eq_iff hne, red r 6 (k - 1) a6, red r' 6 (k - 1) b6]
    have hev2 : k % 2 = 0 := Nat.even_iff.mp hev
    have hc : ((k - 1) % 6 = 5 ∧ k % 6 = 0) ∨ ((k - 1) % 6 = 1 ∧ k % 6 = 2)
        ∨ ((k - 1) % 6 = 3 ∧ k % 6 = 4) := by omega
    rcases hc with ⟨hm, hk6⟩ | ⟨hm, hk6⟩ | ⟨hm, hk6⟩
    · rw [hm, hk6, a5, b5]
      norm_num
    · rw [hm, hk6]
      norm_num
    · rw [hm, hk6, a3, b3]
      norm_num
  · intro k hk hev s hs r r' h1 h2
    have hq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hs2 : s ^ 2 = 2 := by
      rcases hs with rfl | rfl
      · exact hq
      · rw [neg_sq]
        exact hq
    have hne : r - r' ≠ 0 := ne s r r' h1 h2 (by rw [hs2]; norm_num)
    obtain ⟨hr, hr'⟩ := root_rel s r r' h1 h2
    obtain ⟨a3, a5, a7, a8⟩ := P2 s r hs2 hr
    obtain ⟨b3, b5, b7, b8⟩ := P2 s r' hs2 hr'
    rw [div_eq_iff hne, red r 8 (k - 1) a8, red r' 8 (k - 1) b8]
    have hev2 : k % 2 = 0 := Nat.even_iff.mp hev
    have hc : ((k - 1) % 8 = 7 ∧ k % 8 = 0) ∨ ((k - 1) % 8 = 1 ∧ k % 8 = 2)
        ∨ ((k - 1) % 8 = 3 ∧ k % 8 = 4) ∨ ((k - 1) % 8 = 5 ∧ k % 8 = 6) := by omega
    rcases hc with ⟨hm, hk8⟩ | ⟨hm, hk8⟩ | ⟨hm, hk8⟩ | ⟨hm, hk8⟩
    · rw [hm, hk8, a7, b7]
      norm_num
    · rw [hm, hk8]
      norm_num
    · rw [hm, hk8, a3, b3]
      norm_num
    · rw [hm, hk8, a5, b5]
      norm_num
      ring
  · intro k hk hev s hs r r' h1 h2
    have hq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have hs2 : s ^ 2 = 3 := by
      rcases hs with rfl | rfl
      · exact hq
      · rw [neg_sq]
        exact hq
    have hne : r - r' ≠ 0 := ne s r r' h1 h2 (by rw [hs2]; norm_num)
    obtain ⟨hr, hr'⟩ := root_rel s r r' h1 h2
    obtain ⟨a3, a5, a7, a9, a11, a12⟩ := P3 s r hs2 hr
    obtain ⟨b3, b5, b7, b9, b11, b12⟩ := P3 s r' hs2 hr'
    rw [div_eq_iff hne, red r 12 (k - 1) a12, red r' 12 (k - 1) b12]
    have hev2 : k % 2 = 0 := Nat.even_iff.mp hev
    have hc : ((k - 1) % 12 = 11 ∧ k % 12 = 0) ∨ ((k - 1) % 12 = 1 ∧ k % 12 = 2)
        ∨ ((k - 1) % 12 = 3 ∧ k % 12 = 4) ∨ ((k - 1) % 12 = 5 ∧ k % 12 = 6)
        ∨ ((k - 1) % 12 = 7 ∧ k % 12 = 8) ∨ ((k - 1) % 12 = 9 ∧ k % 12 = 10) := by omega
    rcases hc with ⟨hm, hk12⟩ | ⟨hm, hk12⟩ | ⟨hm, hk12⟩ | ⟨hm, hk12⟩ | ⟨hm, hk12⟩ | ⟨hm, hk12⟩
    · rw [hm, hk12, a11, b11]
      norm_num
    · rw [hm, hk12]
      norm_num
    · rw [hm, hk12, a3, b3]
      norm_num
      ring
    · rw [hm, hk12, a5, b5]
      norm_num
    · rw [hm, hk12, a7, b7]
      norm_num
      ring
    · rw [hm, hk12, a9, b9]
      norm_num
      ring
