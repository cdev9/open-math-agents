import OMAStatements.S_mo_467259
import Mathlib

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_467259.main := by
  intro G _ _
  classical
  have h1 : Nat.card (MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G))
      ≤ Nat.card (Subgroup G) :=
    Nat.card_le_card_of_surjective (Quotient.mk _)
      (fun q => Quotient.inductionOn q fun a => ⟨a, rfl⟩)
  have h2 : Nat.card (Subgroup G) ≤ Nat.card (Set {g : G // g ≠ 1}) :=
    Nat.card_le_card_of_injective
      (fun H : Subgroup G => {g : {g : G // g ≠ 1} | (g : G) ∈ H}) (by
        intro H K hHK
        ext x
        by_cases hx : x = 1
        · subst hx
          simp [one_mem]
        · have h := Set.ext_iff.mp hHK ⟨x, hx⟩
          simpa using h)
  have h3 : Nat.card (Set {g : G // g ≠ 1}) = 2 ^ (Fintype.card G - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_set]
    congr 1
    first
      | rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      | simp [Fintype.card_subtype_compl]
  exact h1.trans (h2.trans h3.le)
