import OMAStatements.S_mo_78215
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_78215.main := by
  unfold OMA.S_mo_78215.stepMinus OMA.S_mo_78215.stepPlus
  have p1 : (∏ p ∈ ({5, 7} : Finset ℕ), p) - 1 = 34 := by decide
  have p2 : (∏ p ∈ ({2, 5, 7, 17} : Finset ℕ), p) - 1 = 1189 := by decide
  have p3 : (∏ p ∈ ({5, 11} : Finset ℕ), p) - 1 = 54 := by decide
  have p4 : (∏ p ∈ ({2, 3, 5, 11} : Finset ℕ), p) - 1 = 329 := by decide
  have p5 : (∏ p ∈ ({2, 3, 5, 7, 11, 47} : Finset ℕ), p) - 1 = 108569 := by decide
  have p6 : (∏ p ∈ ({2, 3, 5, 7, 11, 47, 151, 719} : Finset ℕ), p) - 1 = 11787336329 := by decide
  have p7 : (∏ p ∈ ({2, 3, 5, 7, 11, 47, 151, 719} : Finset ℕ), p) + 1 = 11787336331 := by decide
  rw [p1, p2, p3, p4, p5, p6, p7]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Nat.primeFactors] <;> decide
  · simp [Nat.primeFactors] <;> decide
  · simp [Nat.primeFactors] <;> decide
  · simp [Nat.primeFactors] <;> decide
  · simp [Nat.primeFactors] <;> decide
  · intro h
    have h67 : (67 : ℕ) ∈ ({2, 3, 5, 7, 11, 47, 67, 79, 151, 719, 1249, 1783} : Finset ℕ) := by
      decide
    rw [← h, Finset.mem_union] at h67
    rcases h67 with h1 | h1
    · revert h1
      decide
    · have h2 := Nat.dvd_of_mem_primeFactors h1
      norm_num at h2
  · simp [Nat.primeFactors] <;> decide
