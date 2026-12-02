import OMAStatements.S_mo_258440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258440.main := by
  intro V _ _ 𝓑 t k l hk hl
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := fun (T B : Finset V) => T ⊆ B)
    (s := Finset.powersetCard t (Finset.univ : Finset V)) (t := 𝓑)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at key
  have h1 : ∀ T ∈ Finset.powersetCard t (Finset.univ : Finset V),
      (𝓑.filter (fun B => T ⊆ B)).card = l :=
    fun T hT => hl T (Finset.mem_powersetCard.mp hT).2
  have h2 : ∀ B ∈ 𝓑, ((Finset.powersetCard t (Finset.univ : Finset V)).filter
      (fun T => T ⊆ B)).card = k.choose t := by
    intro B hB
    have e : (Finset.powersetCard t (Finset.univ : Finset V)).filter (fun T => T ⊆ B)
        = Finset.powersetCard t B := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩
        exact ⟨h', h⟩
      · rintro ⟨h', h⟩
        exact ⟨⟨Finset.subset_univ _, h⟩, h'⟩
    rw [e, Finset.card_powersetCard, hk B hB]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ] at key
  simp only [smul_eq_mul] at key
  linarith
