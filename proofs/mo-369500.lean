import OMAStatements.S_mo_369500
import Mathlib

namespace OMA.Aux369500

theorem card_congr_equiv (p : ℕ) {H K : Type} [Group H] [Group K] (e : H ≃* K) :
    Nat.card (OMA.S_mo_369500.Elementary p H) = Nat.card (OMA.S_mo_369500.Elementary p K) := by
  refine Nat.card_congr (Equiv.subtypeEquiv (MulEquiv.mapSubgroup e).toEquiv ?_)
  intro A
  constructor
  · rintro ⟨φ⟩
    exact ⟨(e.subgroupMap A).symm.trans φ⟩
  · rintro ⟨φ⟩
    exact ⟨(e.subgroupMap A).trans φ⟩

theorem card_sub (p : ℕ) {G : Type} [Group G] (H : Subgroup G) :
    Nat.card (OMA.S_mo_369500.Elementary p H) =
      Nat.card {A : OMA.S_mo_369500.Elementary p G // A.1 ≤ H} := by
  refine Nat.card_congr ⟨fun B => ⟨⟨B.1.map H.subtype, ?_⟩, Subgroup.map_subtype_le B.1⟩,
    fun A => ⟨A.1.1.subgroupOf H, ?_⟩, ?_, ?_⟩
  · obtain ⟨φ⟩ := B.2
    exact ⟨(B.1.equivMapOfInjective H.subtype H.subtype_injective).symm.trans φ⟩
  · obtain ⟨φ⟩ := A.1.2
    exact ⟨(Subgroup.subgroupOfEquivOfLe A.2).trans φ⟩
  · intro B
    apply Subtype.ext
    exact Subgroup.comap_map_eq_self_of_injective H.subtype_injective B.1
  · intro A
    apply Subtype.ext
    apply Subtype.ext
    exact Subgroup.map_subgroupOf_eq_of_le A.2

theorem double (α β : Type) [Fintype α] [Fintype β] (r : α → β → Prop) :
    ∑ a, Nat.card {b // r a b} = ∑ b, Nat.card {a // r a b} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_comm

end OMA.Aux369500

theorem OMA.solution : type_of% @OMA.S_mo_369500.main := by
  intro p hp G _ _ P
  letI : Fintype (Sylow p G) := Fintype.ofFinite _
  have hQ : ∀ Q : Sylow p G,
      Nat.card {A : OMA.S_mo_369500.Elementary p G // A.1 ≤ (Q : Subgroup G)} =
        Nat.card (OMA.S_mo_369500.Elementary p P) := by
    intro Q
    rw [← OMA.Aux369500.card_sub p (Q : Subgroup G)]
    exact OMA.Aux369500.card_congr_equiv p (Sylow.equiv Q P)
  rw [@OMA.Aux369500.double (OMA.S_mo_369500.Elementary p G) (Sylow p G) (Fintype.ofFinite _) _
    (fun A Q => A.1 ≤ (Q : Subgroup G))]
  simp only [hQ]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
