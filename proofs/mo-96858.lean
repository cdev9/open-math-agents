import OMAStatements.S_mo_96858
import Mathlib

namespace OMA.Aux96858
open OMA.S_mo_96858

open Classical in
theorem key {V : Type} [Fintype V] (G : SimpleGraph V) (τ σ : Setoid V) (hτ : Equitable G τ)
    (hle : τ ≤ σ) (v w : V) (hvw : τ v w) (u : V) :
    ((G.neighborFinset v).filter (fun x => σ u x)).card =
      ((G.neighborFinset w).filter (fun x => σ u x)).card := by
  have fib : ∀ v' : V, ((G.neighborFinset v').filter (fun x => σ u x)).card =
      ∑ q : Quotient τ, (((G.neighborFinset v').filter (fun x => σ u x)).filter
        (fun x => (Quotient.mk τ x) = q)).card :=
    fun v' => Finset.card_eq_sum_card_fiberwise (fun x _ => by simp)
  rw [fib v, fib w]
  apply Finset.sum_congr rfl
  intro q _
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  by_cases hy : σ u y
  · have hset : ∀ v' : V, ((G.neighborFinset v').filter (fun x => σ u x)).filter
        (fun x => (Quotient.mk τ x) = Quotient.mk τ y) =
        (G.neighborFinset v').filter (fun x => τ y x) := by
      intro v'
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hx, _⟩, hq⟩
        exact ⟨hx, τ.symm' (Quotient.eq.mp hq)⟩
      · rintro ⟨hx, hyx⟩
        exact ⟨⟨hx, σ.trans' hy (hle hyx)⟩, Quotient.eq.mpr (τ.symm' hyx)⟩
    rw [hset v, hset w]
    exact hτ v w hvw y
  · have hset : ∀ v' : V, ((G.neighborFinset v').filter (fun x => σ u x)).filter
        (fun x => (Quotient.mk τ x) = Quotient.mk τ y) = ∅ := by
      intro v'
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx hq
      rw [Finset.mem_filter] at hx
      exact hy (σ.trans' hx.2 (hle (Quotient.eq.mp hq)))
    rw [hset v, hset w]

end OMA.Aux96858

open Classical OMA.S_mo_96858 OMA.Aux96858 in
theorem OMA.solution : type_of% @OMA.S_mo_96858.main := by
  intro V _ G π
  have hE : Equitable G (sSup {τ : Setoid V | Equitable G τ ∧ τ ≤ π}) := by
    intro v w hvw
    rw [Setoid.sSup_eq_eqvGen] at hvw
    have hvw' : Relation.EqvGen (fun x y => ∃ r : Setoid V,
        r ∈ {τ : Setoid V | Equitable G τ ∧ τ ≤ π} ∧ r x y) v w := hvw
    clear hvw
    induction hvw' with
    | rel a b h =>
      obtain ⟨τ, hτ, hab⟩ := h
      exact key G τ _ hτ.1 (le_sSup hτ) a b hab
    | refl a =>
      intro u
      rfl
    | symm a b _ ih =>
      intro u
      exact (ih u).symm
    | trans a b c _ _ ih1 ih2 =>
      intro u
      exact (ih1 u).trans (ih2 u)
  refine ⟨sSup {τ : Setoid V | Equitable G τ ∧ τ ≤ π},
    ⟨hE, sSup_le (fun τ hτ => hτ.2), fun τ h1 h2 => le_sSup ⟨h1, h2⟩⟩, ?_⟩
  rintro σ' ⟨h1, h2, h3⟩
  apply le_antisymm
  · exact le_sSup ⟨h1, h2⟩
  · exact h3 _ hE (sSup_le (fun τ hτ => hτ.2))
