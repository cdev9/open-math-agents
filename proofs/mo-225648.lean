import OMAStatements.S_mo_225648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225648.main := by
  have v2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ => rfl
  refine ⟨![![1/2, 1/3, 1/6], ![1/6, 1/2, 1/3]], ![1/3, 1/3, 1/3], ?_, ?_, ?_, ?_⟩
  · intro x
    unfold OMA.S_mo_225648.ProbabilityMass
    fin_cases x
    · constructor
      · intro i
        fin_cases i <;> norm_num [v2]
      · norm_num [Fin.sum_univ_three, v2]
    · constructor
      · intro i
        fin_cases i <;> norm_num [v2]
      · norm_num [Fin.sum_univ_three, v2]
  · unfold OMA.S_mo_225648.ProbabilityMass
    constructor
    · intro i
      fin_cases i <;> norm_num [v2]
    · norm_num [Fin.sum_univ_three, v2]
  · intro E
    have hs : ∀ f : Fin 3 → ℝ, ∑ j ∈ E, f j
        = (if (0 : Fin 3) ∈ E then f 0 else 0) + (if (1 : Fin 3) ∈ E then f 1 else 0)
          + (if (2 : Fin 3) ∈ E then f 2 else 0) := by
      intro f
      have h := Finset.sum_ite_mem Finset.univ E f
      rw [Finset.univ_inter, Fin.sum_univ_three] at h
      exact h.symm
    have key : ((∑ j ∈ E, (![![1/2, 1/3, 1/6], ![1/6, 1/2, 1/3]] : Fin 2 → Fin 3 → ℝ) 0 j
          ≤ ∑ j ∈ E, (![1/3, 1/3, 1/3] : Fin 3 → ℝ) j) ∨
        (∑ j ∈ E, (![![1/2, 1/3, 1/6], ![1/6, 1/2, 1/3]] : Fin 2 → Fin 3 → ℝ) 1 j
          ≤ ∑ j ∈ E, (![1/3, 1/3, 1/3] : Fin 3 → ℝ) j)) ∧
        ((∑ j ∈ E, (![1/3, 1/3, 1/3] : Fin 3 → ℝ) j
          ≤ ∑ j ∈ E, (![![1/2, 1/3, 1/6], ![1/6, 1/2, 1/3]] : Fin 2 → Fin 3 → ℝ) 0 j) ∨
        (∑ j ∈ E, (![1/3, 1/3, 1/3] : Fin 3 → ℝ) j
          ≤ ∑ j ∈ E, (![![1/2, 1/3, 1/6], ![1/6, 1/2, 1/3]] : Fin 2 → Fin 3 → ℝ) 1 j)) := by
      simp only [hs]
      by_cases h0 : (0 : Fin 3) ∈ E <;> by_cases h1 : (1 : Fin 3) ∈ E <;>
        by_cases h2 : (2 : Fin 3) ∈ E <;> norm_num [h0, h1, h2, v2]
    obtain ⟨h1 | h1, h2 | h2⟩ := key
    · exact ⟨⟨0, h1⟩, ⟨0, h2⟩⟩
    · exact ⟨⟨0, h1⟩, ⟨1, h2⟩⟩
    · exact ⟨⟨1, h1⟩, ⟨0, h2⟩⟩
    · exact ⟨⟨1, h1⟩, ⟨1, h2⟩⟩
  · rintro ⟨μ, ⟨hμ0, hμ1⟩, hμ⟩
    have h0 := hμ 0
    have h1 := hμ 1
    simp [Fin.sum_univ_two] at h0 h1 hμ1
    linarith [hμ0 0, hμ0 1]
