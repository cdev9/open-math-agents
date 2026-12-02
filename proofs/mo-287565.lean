import OMAStatements.S_mo_287565
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_287565.main := by
  intro n hn G _ _ M x hM
  classical
  have hf : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (fun p : Fin n × Fin n => x p.2 - x p.1) p ∈ (Finset.univ : Finset G).erase 0 := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h0
    apply hp.2.2
    have h1 : x p.2 = x p.1 := sub_eq_zero.mp h0
    exact (x.injective h1).symm
  have hs : ((Finset.univ : Finset (Fin n)).offDiag).card = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  have hTne : ((Finset.univ : Finset G).erase 0).Nonempty := by
    refine ⟨_, hf ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) ?_⟩
    rw [Finset.mem_offDiag]
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    simp [Fin.ext_iff]
  have hT : ((Finset.univ : Finset G).erase 0).card = Fintype.card G - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hTpos : (0 : ℚ) < (((Finset.univ : Finset G).erase 0).card : ℚ) := by
    exact_mod_cast hTne.card_pos
  obtain ⟨t, ht, hcard⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b := ((((Finset.univ : Finset (Fin n)).offDiag).card : ℚ))
      / (((Finset.univ : Finset G).erase 0).card : ℚ)) hf hTne (by
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne'])
  have hmem : ∀ p ∈ ((Finset.univ : Finset (Fin n)).offDiag).filter
      (fun p : Fin n × Fin n => x p.2 - x p.1 = t), x p.2 = x p.1 + t := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).2
    rw [← h1]
    abel
  refine ⟨t, ((Finset.univ : Finset (Fin n)).offDiag).filter
    (fun p : Fin n × Fin n => x p.2 - x p.1 = t), (Finset.mem_erase.mp ht).1, hmem, ?_, ?_⟩
  · show _ ∧ _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp q hq hpq
      have e1 := hmem p (Finset.mem_coe.mp hp)
      have e2 := hmem q (Finset.mem_coe.mp hq)
      have hpq' : p.1 = q.1 := hpq
      have h2 : x p.2 = x q.2 := by rw [e1, e2, hpq']
      exact Prod.ext hpq' (x.injective h2)
    · intro p hp q hq hpq
      have e1 := hmem p (Finset.mem_coe.mp hp)
      have e2 := hmem q (Finset.mem_coe.mp hq)
      have hpq' : p.2 = q.2 := hpq
      have h2 : x p.1 = x q.1 := by
        have h3 : x p.1 + t = x q.1 + t := by rw [← e1, ← e2, hpq']
        exact add_right_cancel h3
      exact Prod.ext (x.injective h2) hpq'
    · intro p hp
      exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2
    · intro p hp q hq
      apply hM
      rw [hmem p hp, hmem q hq]
      abel
  · rw [div_le_iff₀ hTpos] at hcard
    have h' : ((Finset.univ : Finset (Fin n)).offDiag).card
        ≤ (((Finset.univ : Finset (Fin n)).offDiag).filter
          (fun p : Fin n × Fin n => x p.2 - x p.1 = t)).card
          * ((Finset.univ : Finset G).erase 0).card := by
      exact_mod_cast hcard
    rw [hs, hT] at h'
    exact h'.trans (le_of_eq (Nat.mul_comm _ _))
