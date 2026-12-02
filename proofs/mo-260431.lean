import OMAStatements.S_mo_260431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260431.main := by
  constructor
  · refine ⟨{0, 1/2, 1}, Finset.card_eq_three.mpr
      ⟨0, 1/2, 1, by norm_num, by norm_num, by norm_num, rfl⟩, ?_, ?_⟩
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> constructor <;> norm_num
    · intro Q hQ
      have hQ' : ∀ x ∈ Q, x = 0 ∨ x = 1/2 ∨ x = 1 := by
        intro x hx
        have h := hQ hx
        simpa only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] using h
      by_cases hhalf : (1/2 : ℝ) ∈ Q
      · refine ⟨{x | x ∈ Set.Icc (0:ℝ) 1 ∧ (x = 0 → (0:ℝ) ∈ Q) ∧ (x = 1 → (1:ℝ) ∈ Q)},
          ⟨fun x hx => hx.1, Or.inl ?_⟩, ?_⟩
        · refine ⟨fun x hx y hy z hz => ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, ?_, ?_⟩⟩
          · intro hz0
            apply hx.2.1
            have h1 := hz.1
            have h2 := hx.1.1
            linarith
          · intro hz1
            apply hy.2.2
            have h1 := hz.2
            have h2 := hy.1.2
            linarith
        · ext x
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨_, h0, h1⟩, rfl | rfl | rfl⟩
            · exact h0 rfl
            · exact hhalf
            · exact h1 rfl
          · intro hx
            have hxP := hQ' x hx
            refine ⟨⟨?_, ?_, ?_⟩, hxP⟩
            · rcases hxP with rfl | rfl | rfl <;> constructor <;> norm_num
            · intro h
              rw [h] at hx
              exact hx
            · intro h
              rw [h] at hx
              exact hx
      · refine ⟨Q, ⟨?_, Or.inr ?_⟩, ?_⟩
        · intro x hx
          rcases hQ' x hx with rfl | rfl | rfl <;> constructor <;> norm_num
        · refine ⟨fun x hx y hy z hz => ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, ?_⟩⟩
          intro hzQ
          rcases hQ' z hzQ with h0 | h0 | h0
          · have hx0 : x = 0 := le_antisymm (h0 ▸ hz.1) hx.1.1
            apply hx.2
            rw [hx0, ← h0]
            exact hzQ
          · apply hhalf
            rw [← h0]
            exact hzQ
          · have hy1 : y = 1 := le_antisymm hy.1.2 (h0 ▸ hz.2)
            apply hy.2
            rw [hy1, ← h0]
            exact hzQ
        · exact Set.inter_eq_left.mpr hQ
  · intro P hcard hsub hsh
    have hmem : ∀ i : Fin P.card, P.orderEmbOfFin rfl i ∈ P :=
      fun i => Finset.orderEmbOfFin_mem P rfl i
    have hmono := (P.orderEmbOfFin rfl).strictMono
    obtain ⟨a, b, c, d, haP, hbP, hcP, hdP, hab, hbc, hcd⟩ :
        ∃ a b c d : ℝ, a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ d ∈ P ∧ a < b ∧ b < c ∧ c < d := by
      refine ⟨P.orderEmbOfFin rfl ⟨0, by omega⟩, P.orderEmbOfFin rfl ⟨1, by omega⟩,
        P.orderEmbOfFin rfl ⟨2, by omega⟩, P.orderEmbOfFin rfl ⟨3, by omega⟩,
        hmem _, hmem _, hmem _, hmem _, hmono ?_, hmono ?_, hmono ?_⟩
      all_goals exact Fin.mk_lt_mk.mpr (by norm_num)
    obtain ⟨s, ⟨hs01, hs⟩, hsQ⟩ := hsh {a, c} (by
      intro x hx
      rcases hx with h | h
      · rw [h]
        exact haP
      · have h' : x = c := h
        rw [h']
        exact hcP)
    have has : a ∈ s := by
      have h : a ∈ s ∩ (P : Set ℝ) := by
        rw [hsQ]
        exact Set.mem_insert _ _
      exact h.1
    have hcs : c ∈ s := by
      have h : c ∈ s ∩ (P : Set ℝ) := by
        rw [hsQ]
        exact Set.mem_insert_of_mem _ rfl
      exact h.1
    have hbs : b ∉ s := by
      intro h
      have h2 : b ∈ ({a, c} : Set ℝ) := by
        rw [← hsQ]
        exact ⟨h, hbP⟩
      rcases h2 with h1 | h1
      · linarith
      · have h3 : b = c := h1
        linarith
    have hds : d ∉ s := by
      intro h
      have h2 : d ∈ ({a, c} : Set ℝ) := by
        rw [← hsQ]
        exact ⟨h, hdP⟩
      rcases h2 with h1 | h1
      · linarith
      · have h3 : d = c := h1
        linarith
    rcases hs with hs | hs
    · exact hbs (hs.out has hcs ⟨hab.le, hbc.le⟩)
    · have hb' : b ∈ Set.Icc (0:ℝ) 1 \ s := ⟨hsub hbP, hbs⟩
      have hd' : d ∈ Set.Icc (0:ℝ) 1 \ s := ⟨hsub hdP, hds⟩
      exact (hs.out hb' hd' ⟨hbc.le, hcd.le⟩).2 hcs
