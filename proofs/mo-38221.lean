import OMAStatements.S_mo_38221
import Mathlib

namespace OMA.Aux38221

theorem mem_boundary_iff (n p r : ℕ) (x : Finset (Fin n)) :
    x ∈ OMA.S_mo_38221.boundary n (OMA.S_mo_38221.ball n p) r ↔ p < x.card ∧ x.card ≤ p + r := by
  unfold OMA.S_mo_38221.boundary OMA.S_mo_38221.ball
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, y, hy, hyr⟩
    constructor
    · by_contra hlt
      push_neg at hlt
      have h0 := h1 x hlt
      simp [OMA.S_mo_38221.dist] at h0
    · have hsub : x ⊆ y ∪ symmDiff x y := by
        intro a ha
        by_cases hay : a ∈ y
        · exact Finset.mem_union_left _ hay
        · exact Finset.mem_union_right _ (by simp [Finset.mem_symmDiff, ha, hay])
      have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      unfold OMA.S_mo_38221.dist at hyr
      omega
  · rintro ⟨h1, h2⟩
    constructor
    · intro y hy
      unfold OMA.S_mo_38221.dist
      rw [Finset.card_pos]
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hxy : x = y := symmDiff_eq_bot.mp hne
      rw [hxy] at h1
      omega
    · obtain ⟨y, hyx, hyc⟩ := Finset.exists_subset_card_eq (le_of_lt h1)
      refine ⟨y, by omega, ?_⟩
      unfold OMA.S_mo_38221.dist
      have hsd : symmDiff x y = x \ y := by
        ext a
        simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
        constructor
        · rintro (h | h)
          · exact h
          · exact absurd (hyx h.1) h.2
        · intro h
          exact Or.inl h
      have h4 := Finset.card_sdiff_add_card_eq_card hyx
      rw [hsd]
      omega

end OMA.Aux38221

theorem OMA.solution : type_of% @OMA.S_mo_38221.main := by
  intro n p r
  have heq : OMA.S_mo_38221.boundary n (OMA.S_mo_38221.ball n p) r
      = OMA.S_mo_38221.ball n (p + r) \ OMA.S_mo_38221.ball n p := by
    ext x
    rw [OMA.Aux38221.mem_boundary_iff]
    simp only [OMA.S_mo_38221.ball, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  refine ⟨heq, ?_⟩
  rw [heq]
  have hU : OMA.S_mo_38221.ball n (p + r) \ OMA.S_mo_38221.ball n p
      = (Finset.Ioc p (p + r)).biUnion
          (fun i => Finset.powersetCard i (Finset.univ : Finset (Fin n))) := by
    ext x
    simp only [OMA.S_mo_38221.ball, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Ioc, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h
      exact ⟨x.card, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [hU, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    show Disjoint (Finset.powersetCard i (Finset.univ : Finset (Fin n)))
      (Finset.powersetCard j (Finset.univ : Finset (Fin n)))
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    rw [Finset.mem_powersetCard] at hx hx'
    exact hij (hx.2.symm.trans hx'.2)
