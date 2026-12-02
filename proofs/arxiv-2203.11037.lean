import OMAStatements.S_arxiv_2203_11037
import Mathlib

namespace OMA.Aux220311037

open OMA.S_arxiv_2203_11037

lemma pos (w Z : ℕ → ℕ → ℝ) (hw : ∀ i j, 0 < w i j) (hZ11 : 0 < Z 1 1)
    (hz : ∀ n m, ¬ (1 ≤ m ∧ m ≤ n) → Z n m = 0)
    (hrec : ∀ n m, 1 ≤ m → m ≤ n → (n, m) ≠ (1, 1) →
      Z n m = w n m * (Z (n - 1) m + Z n (m - 1))) :
    ∀ s, ∀ n m, n + m = s → 1 ≤ m → m ≤ n → 0 < Z n m := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro n m hs h1 h2
    by_cases h11 : (n, m) = (1, 1)
    · rw [Prod.mk.injEq] at h11
      rw [h11.1, h11.2]
      exact hZ11
    · rw [hrec n m h1 h2 h11]
      apply mul_pos (hw n m)
      have hA : 0 ≤ Z (n - 1) m := by
        by_cases hA' : m ≤ n - 1
        · exact (ih (n - 1 + m) (by omega) (n - 1) m rfl h1 hA').le
        · rw [hz (n - 1) m (by omega)]
      have hB : 0 ≤ Z n (m - 1) := by
        by_cases hB' : 1 ≤ m - 1
        · exact (ih (n + (m - 1)) (by omega) n (m - 1) rfl hB' (by omega)).le
        · rw [hz n (m - 1) (by omega)]
      by_cases hc : m ≤ n - 1
      · have h3 := ih (n - 1 + m) (by omega) (n - 1) m rfl h1 hc
        linarith
      · have hn2 : 2 ≤ n := by
          by_contra hcon
          apply h11
          rw [Prod.mk.injEq]
          constructor <;> omega
        have h3 := ih (n + (m - 1)) (by omega) n (m - 1) rfl (by omega) (by omega)
        linarith

lemma col1 (w Z : ℕ → ℕ → ℝ)
    (hz : ∀ n m, ¬ (1 ≤ m ∧ m ≤ n) → Z n m = 0)
    (hrec : ∀ n m, 1 ≤ m → m ≤ n → (n, m) ≠ (1, 1) →
      Z n m = w n m * (Z (n - 1) m + Z n (m - 1))) :
    ∀ k : ℕ, Z (k + 2) 1 = Z 2 1 * ∏ i ∈ Finset.Icc 3 (k + 2), w i 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hrec (k + 3) 1 (le_refl 1) (by omega) (by
      intro h
      rw [Prod.mk.injEq] at h
      omega)
    have h2 : Z (k + 3) (1 - 1) = 0 := hz (k + 3) (1 - 1) (by omega)
    have h3 : Z (k + 3 - 1) 1 = Z (k + 2) 1 := rfl
    have e : k + 1 + 2 = k + 3 := by omega
    rw [e, h1, h2, h3, ih, Finset.prod_Icc_succ_top (by omega : 3 ≤ k + 2 + 1)]
    ring

end OMA.Aux220311037

open OMA.S_arxiv_2203_11037 OMA.Aux220311037 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main := by
  intro w Z hw hZ11 hz hrec
  have P1 : ∀ n m, 1 ≤ m → m ≤ n → 0 < Z n m :=
    fun n m h1 h2 => pos w Z hw hZ11 hz hrec (n + m) n m rfl h1 h2
  refine ⟨P1, ?_, ?_⟩
  · intro n m hm2 hmn
    have a := (P1 (n - 1) m (by omega) (by omega)).ne'
    have b := (P1 n (m - 1) (by omega) (by omega)).ne'
    have c := (P1 (n - 1) (m - 1) (by omega) (by omega)).ne'
    have hr := hrec n m (by omega) (by omega) (by
      intro h
      rw [Prod.mk.injEq] at h
      omega)
    unfold U V
    constructor
    · rw [hr]
      field_simp
    · rw [hr]
      field_simp
      ring
  · have h22 : Z 2 2 = w 2 2 * Z 2 1 := by
      have h1 := hrec 2 2 (by norm_num) (le_refl 2) (by
        intro h
        rw [Prod.mk.injEq] at h
        omega)
      have h2 : Z (2 - 1) 2 = 0 := hz (2 - 1) 2 (by omega)
      have h3 : Z 2 (2 - 1) = Z 2 1 := rfl
      rw [h1, h2, h3, zero_add]
    have h21 : Z 2 1 ≠ 0 := (P1 2 1 (le_refl 1) (by norm_num)).ne'
    have hw22 : w 2 2 ≠ 0 := (hw 2 2).ne'
    have key : ∀ k : ℕ, Z (k + 2) 2 = Z 2 1 * ∑ l ∈ Finset.Icc 2 (k + 2),
        (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2 := by
      intro k
      induction k with
      | zero =>
        rw [h22]
        simp
        ring
      | succ k ih =>
        have h1 := hrec (k + 3) 2 (by norm_num) (by omega) (by
          intro h
          rw [Prod.mk.injEq] at h
          omega)
        have h3 : Z (k + 3 - 1) 2 = Z (k + 2) 2 := rfl
        have h4 : Z (k + 3) (2 - 1) = Z (k + 3) 1 := rfl
        have hc := col1 w Z hz hrec (k + 1)
        have e : k + 1 + 2 = k + 3 := by omega
        rw [e] at hc ⊢
        rw [h1, h3, h4, ih, hc, Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 2 + 1)]
        have hsum : ∑ l ∈ Finset.Icc 2 (k + 2),
            (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2 + 1), w j 2
            = (∑ l ∈ Finset.Icc 2 (k + 2),
              (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2)
                * w (k + 3) 2 := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro l hl
          rw [Finset.mem_Icc] at hl
          rw [Finset.prod_Icc_succ_top (by omega : l ≤ k + 2 + 1)]
          ring
        rw [hsum]
        simp only [Finset.Icc_self, Finset.prod_singleton]
        ring
    intro k
    have hk := key k
    rw [add_comm 2 k, hk, h22]
    field_simp
