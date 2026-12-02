import OMAStatements.S_mo_242605
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_242605.main := by
  intro p n k t hp hk hkn hpt
  have hsub : OMA.S_mo_242605.selections p n k ⊆
      (((Ioo 0 t).powersetCard (n - k + 1)) ×ˢ ((Ioo 0 p).powersetCard (k - 1))).image
        (fun ab => ab.1 ∪ ab.2) := by
    intro s hs
    unfold OMA.S_mo_242605.selections at hs
    rw [mem_filter, mem_powersetCard] at hs
    obtain ⟨⟨hsp, hcard⟩, -, hprod⟩ := hs
    have hsmall : n - k + 1 ≤ (s.filter (fun x => x < t)).card := by
      by_contra hlt
      push_neg at hlt
      have hbig : k ≤ (s.filter (fun x => ¬ x < t)).card := by
        have h0 := Finset.card_filter_add_card_filter_not (s := s) (fun x => x < t)
        omega
      obtain ⟨u, hu, hucard⟩ := Finset.exists_subset_card_eq hbig
      have hu' : u ∈ s.powersetCard k :=
        mem_powersetCard.mpr ⟨hu.trans (filter_subset _ _), hucard⟩
      have h1 := hprod u hu'
      have h2 : t ^ u.card ≤ ∏ x ∈ u, x := by
        apply Finset.pow_card_le_prod
        intro x hx
        have hx1 := hu hx
        rw [mem_filter] at hx1
        exact not_lt.mp hx1.2
      rw [hucard] at h2
      omega
    obtain ⟨A, hA, hAcard⟩ := Finset.exists_subset_card_eq hsmall
    have hAs : A ⊆ s := hA.trans (filter_subset _ _)
    rw [mem_image]
    refine ⟨(A, s \ A), ?_, ?_⟩
    · rw [mem_product, mem_powersetCard, mem_powersetCard]
      refine ⟨⟨?_, hAcard⟩, ⟨?_, ?_⟩⟩
      · intro x hx
        have hx1 := hA hx
        rw [mem_filter] at hx1
        have hx2 := hsp hx1.1
        rw [mem_Ioo] at hx2 ⊢
        exact ⟨hx2.1, hx1.2⟩
      · exact sdiff_subset.trans hsp
      · show (s \ A).card = k - 1
        rw [card_sdiff_of_subset hAs]
        omega
    · show A ∪ s \ A = s
      exact union_sdiff_of_subset hAs
  calc (OMA.S_mo_242605.selections p n k).card
      ≤ ((((Ioo 0 t).powersetCard (n - k + 1)) ×ˢ ((Ioo 0 p).powersetCard (k - 1))).image
        (fun ab => ab.1 ∪ ab.2)).card := card_le_card hsub
    _ ≤ (((Ioo 0 t).powersetCard (n - k + 1)) ×ˢ ((Ioo 0 p).powersetCard (k - 1))).card :=
      card_image_le
    _ = (t - 1).choose (n - k + 1) * (p - 1).choose (k - 1) := by
      rw [card_product, card_powersetCard, card_powersetCard, Nat.card_Ioo, Nat.card_Ioo]
      simp
