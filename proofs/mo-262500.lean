import OMAStatements.S_mo_262500
import Mathlib

namespace OMA.Aux262500

lemma aux (a b : ℕ) : (a + 1).choose 2 + (b + 1).choose 2 ≤ (a + b + 1).choose 2 := by
  have h : (((a + 1).choose 2 + (b + 1).choose 2 : ℕ) : ℚ) ≤ (((a + b + 1).choose 2 : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast
    have ha : (0 : ℚ) ≤ a := Nat.cast_nonneg a
    have hb : (0 : ℚ) ≤ b := Nat.cast_nonneg b
    nlinarith [mul_nonneg ha hb]
  exact_mod_cast h

lemma main_aux : ∀ (q : ℕ) (n : ℕ) (i : Fin (q + 1) → ℕ), (∀ j, 1 ≤ i j) → ∑ j, i j = n →
    q + 1 ≤ n ∧ ∑ j, (i j).choose 2 ≤ (n - (q + 1) + 1).choose 2 := by
  intro q
  induction q with
  | zero =>
    intro n i hi hs
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs ⊢
    have h0 := hi 0
    have e : n - (0 + 1) + 1 = i 0 := by omega
    rw [e]
    exact ⟨by omega, le_refl _⟩
  | succ q ih =>
    intro n i hi hs
    rw [Fin.sum_univ_succ] at hs ⊢
    obtain ⟨hm, hle⟩ := ih (∑ j : Fin (q + 1), i j.succ) (fun j => i j.succ) (fun j => hi _) rfl
    have ha := hi 0
    constructor
    · omega
    · obtain ⟨a', ha'⟩ : ∃ a', i 0 = a' + 1 := ⟨i 0 - 1, by omega⟩
      have h := aux a' ((∑ j : Fin (q + 1), i j.succ) - (q + 1))
      have e : n - (q + 1 + 1) + 1 = a' + ((∑ j : Fin (q + 1), i j.succ) - (q + 1)) + 1 := by omega
      rw [e, ha']
      exact le_trans (Nat.add_le_add_left hle _) h

end OMA.Aux262500

theorem OMA.solution : type_of% @OMA.S_mo_262500.main := by
  intro n q i hq hi hs
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  exact (OMA.Aux262500.main_aux q' n i hi hs).2
