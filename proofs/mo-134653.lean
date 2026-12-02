import OMAStatements.S_mo_134653
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134653.main := by
  intro R _ x u h0 h1 hrec
  have key : ∀ j : ℕ, u (j + 1) ^ 2 - u j ^ 2 = u (2 * j + 2) ∧
      u (j + 1) * u (j + 2) - u j * u (j + 1) = u (2 * j + 3) := by
    intro j
    induction j with
    | zero =>
      have e2 : u 2 = x * u 1 - u 0 := hrec 0
      have e3 : u 3 = x * u 2 - u 1 := hrec 1
      show u 1 ^ 2 - u 0 ^ 2 = u 2 ∧ u 1 * u 2 - u 0 * u 1 = u 3
      constructor
      · rw [e2, h0, h1]; ring
      · rw [e3, e2, h0, h1]; ring
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have e1 : u (j + 2) = x * u (j + 1) - u j := hrec j
      have e2 : u (j + 3) = x * u (j + 2) - u (j + 1) := hrec (j + 1)
      have e3 : u (2 * j + 4) = x * u (2 * j + 3) - u (2 * j + 2) := hrec (2 * j + 2)
      have e4 : u (2 * j + 5) = x * u (2 * j + 4) - u (2 * j + 3) := hrec (2 * j + 3)
      have g1 : u (j + 2) ^ 2 - u (j + 1) ^ 2 = u (2 * j + 4) := by
        linear_combination (-1 : R) * e3 + x * ih2 - ih1 + (u (j + 2) - u j) * e1
      have g2 : u (j + 2) * u (j + 3) - u (j + 1) * u (j + 2) = u (2 * j + 5) := by
        linear_combination (-1 : R) * e4 + x * g1 - ih2 - u (j + 1) * e1 + u (j + 2) * e2
      exact ⟨g1, g2⟩
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := (key j).1
  have e : 2 * (j + 1) = 2 * j + 2 := by ring
  rw [e, Nat.add_sub_cancel]
  exact h
