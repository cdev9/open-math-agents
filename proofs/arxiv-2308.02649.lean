import OMAStatements.S_arxiv_2308_02649
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649.main := by
  intro n σ hσ i hi
  set j := σ i with hj
  have hjlt : (j : ℕ) < 2 * n := j.isLt
  have hrevj : Fin.rev j ≠ j := by
    intro h
    have h' := congrArg Fin.val h
    rw [Fin.val_rev] at h'
    omega
  let μ : Fin (2 * n) → ℤ := fun k => if k = j then 1 else if k = Fin.rev j then -1 else 0
  have hμj : μ j = 1 := by simp [μ]
  have hμr : μ (Fin.rev j) = -1 := by simp [μ, hrevj]
  have hμ0 : ∀ k, k ≠ j → k ≠ Fin.rev j → μ k = 0 := by
    intro k h1 h2
    simp [μ, h1, h2]
  have hμvals : ∀ k, μ k = 1 ∨ μ k = -1 ∨ μ k = 0 := by
    intro k
    by_cases h1 : k = j
    · left
      rw [h1]
      exact hμj
    · by_cases h2 : k = Fin.rev j
      · right
        left
        rw [h2]
        exact hμr
      · right
        right
        exact hμ0 k h1 h2
  have hμneg : ∀ k, μ k = -1 → k = Fin.rev j := by
    intro k hk
    by_contra h2
    by_cases h1 : k = j
    · rw [h1, hμj] at hk
      norm_num at hk
    · rw [hμ0 k h1 h2] at hk
      norm_num at hk
  have hμX : μ ∈ OMA.S_arxiv_2308_02649.X0 n := by
    show ∃ w : ℤ, ∀ k : Fin (2 * n), (k : ℕ) < n → μ k + μ (Fin.rev k) = w
    refine ⟨0, ?_⟩
    intro k _
    by_cases h1 : k = j
    · rw [h1, hμj, hμr]
      norm_num
    · by_cases h2 : k = Fin.rev j
      · rw [h2, Fin.rev_rev, hμj, hμr]
        norm_num
      · have h3 : Fin.rev k ≠ j := by
          intro h
          apply h2
          rw [← h, Fin.rev_rev]
        have h4 : Fin.rev k ≠ Fin.rev j := by
          intro h
          exact h1 (Fin.rev_injective h)
        rw [hμ0 k h1 h2, hμ0 _ h3 h4]
        norm_num
  obtain ⟨w, hw⟩ := hσ μ hμX
  have hwi : μ j + μ (σ (Fin.rev i)) = w := hw i hi
  rw [hμj] at hwi
  have hm : ∃ m' : Fin (2 * n), (m' : ℕ) < n ∧
      (σ m' = Fin.rev j ∨ σ (Fin.rev m') = Fin.rev j) := by
    by_cases hlt : ((σ.symm (Fin.rev j) : Fin (2 * n)) : ℕ) < n
    · exact ⟨σ.symm (Fin.rev j), hlt, Or.inl (σ.apply_symm_apply _)⟩
    · refine ⟨Fin.rev (σ.symm (Fin.rev j)), ?_, Or.inr ?_⟩
      · rw [Fin.val_rev]
        have hlt2 := (σ.symm (Fin.rev j)).isLt
        omega
      · rw [Fin.rev_rev]
        exact σ.apply_symm_apply _
  obtain ⟨m', hm'lt, hm'⟩ := hm
  have hwm : μ (σ m') + μ (σ (Fin.rev m')) = w := hw m' hm'lt
  have hkey : μ (σ (Fin.rev i)) = -1 := by
    rcases hm' with h | h
    · rw [h, hμr] at hwm
      rcases hμvals (σ (Fin.rev m')) with h1 | h1 | h1 <;>
        rcases hμvals (σ (Fin.rev i)) with h2 | h2 | h2 <;> omega
    · rw [h, hμr] at hwm
      rcases hμvals (σ m') with h1 | h1 | h1 <;>
        rcases hμvals (σ (Fin.rev i)) with h2 | h2 | h2 <;> omega
  have hfin := hμneg _ hkey
  rw [hfin, Fin.val_rev]
  omega
