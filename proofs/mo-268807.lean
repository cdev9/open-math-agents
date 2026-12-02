import OMAStatements.S_mo_268807
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_268807.main := by
  rintro ⟨c, hc, N, h⟩
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, N ≤ m ∧ 2 < c * (m : ℝ) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / c)
    refine ⟨max N k, le_max_left _ _, ?_⟩
    have h1 : (k : ℝ) ≤ ((max N k : ℕ) : ℝ) := by exact_mod_cast le_max_right N k
    have h2 : 2 / c < ((max N k : ℕ) : ℝ) := lt_of_lt_of_le hk h1
    rw [div_lt_iff₀ hc] at h2
    linarith
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp at hm2
      linarith
    · exact h0
  have hinj : Set.InjOn (fun y => (Finset.range (m + 1)).erase y) (Finset.range m : Set ℕ) := by
    intro y1 hy1 y2 hy2 heq
    by_contra hne
    have hy1' : y1 < m := Finset.mem_range.mp hy1
    have h3 : y1 ∈ (Finset.range (m + 1)).erase y2 := by
      rw [Finset.mem_erase]
      exact ⟨hne, Finset.mem_range.mpr (by omega)⟩
    have heq' : (Finset.range (m + 1)).erase y1 = (Finset.range (m + 1)).erase y2 := heq
    rw [← heq'] at h3
    simp at h3
  obtain ⟨A, hA⟩ : ∃ A : Finset (Finset ℕ),
      A = (Finset.range m).image (fun y => (Finset.range (m + 1)).erase y) := ⟨_, rfl⟩
  have hAcard : A.card = m := by
    rw [hA, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hAk : ∀ S ∈ A, S.card = m := by
    intro S hS
    rw [hA] at hS
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hS
    have hy' : y < m := Finset.mem_range.mp hy
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    simp
  obtain ⟨B, hB⟩ := h m m hm1 hm1 le_rfl A hAcard hAk
  have hcard : (OMA.S_mo_268807.singletons A B).card ≤ 2 := by
    by_cases hempty : OMA.S_mo_268807.singletons A B = ∅
    · rw [hempty]
      simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      simp only [OMA.S_mo_268807.singletons, Finset.mem_filter] at hx
      obtain ⟨hxB, S, hS, hSx⟩ := hx
      rw [hA] at hS
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hS
      have hsub : OMA.S_mo_268807.singletons A B ⊆ {x, y} := by
        intro x' hx'
        simp only [OMA.S_mo_268807.singletons, Finset.mem_filter] at hx'
        obtain ⟨hx'B, S', hS', hS'x⟩ := hx'
        rw [hA] at hS'
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hS'
        have h1 : x' ∈ (Finset.range (m + 1)).erase y' ∩ B := by
          rw [hS'x]
          exact Finset.mem_singleton_self x'
        have h2 : x' ∈ Finset.range (m + 1) :=
          (Finset.mem_erase.mp (Finset.mem_inter.mp h1).1).2
        by_cases hxy : x' = y
        · rw [hxy]
          simp
        · have h3 : x' ∈ (Finset.range (m + 1)).erase y ∩ B := by
            rw [Finset.mem_inter, Finset.mem_erase]
            exact ⟨⟨hxy, h2⟩, hx'B⟩
          rw [hSx] at h3
          have h4 : x' = x := Finset.mem_singleton.mp h3
          rw [h4]
          simp
      calc (OMA.S_mo_268807.singletons A B).card ≤ ({x, y} : Finset ℕ).card :=
            Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
  have hpow : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
    apply Real.one_le_rpow
    · exact_mod_cast hm0
    · positivity
  have hfin : c * (m : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ 2 := by
    refine le_trans hB ?_
    exact_mod_cast hcard
  have hcm : 0 < c * (m : ℝ) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hpow (le_of_lt hcm)]
