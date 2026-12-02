import OMAStatements.S_mo_346972
import Mathlib

namespace OMA.Aux346972

open OMA.S_mo_346972

lemma upper (K : Type) [CommRing K] [Fintype K] [DecidableEq K] (m : ℕ)
    (h : ∀ c : K, (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K =>
      A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ c)).card < m) :
    Covers K 2 m := by
  intro Q hQ c
  by_contra hne
  push_neg at hne
  have hsub : Q ⊆ Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K =>
      A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ c) := by
    intro A hA
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← Matrix.det_fin_two]
    exact hne A hA
  have h1 := Finset.card_le_card hsub
  have h2 := h c
  omega

lemma lower (K : Type) [CommRing K] [Fintype K] [DecidableEq K] (m : ℕ) (c : K)
    (h : m ≤ (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) K =>
      A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ c)).card) :
    ¬ Covers K 2 m := by
  intro hc
  obtain ⟨A, hA, hdet⟩ := hc _ h c
  rw [Finset.mem_filter] at hA
  apply hA.2
  rw [← Matrix.det_fin_two]
  exact hdet

lemma cnt2 : ∀ c : ZMod 2, (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) =>
      A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ c)).card < 11 := by decide

lemma cnt2' : (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) =>
      A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 1)).card = 10 := by decide

set_option maxRecDepth 100000 in
lemma cnt3 : ∀ c : ZMod 3, (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod 3) =>
      A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ c)).card < 58 := by decide

set_option maxRecDepth 100000 in
lemma cnt3' : (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod 3) =>
      A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 1)).card = 57 := by decide

lemma n2 : N 2 2 = 11 := by decide

lemma n3 : N 3 2 = 58 := by decide

end OMA.Aux346972

open OMA.S_mo_346972 OMA.Aux346972 in
theorem OMA.solution : type_of% @OMA.S_mo_346972.main := by
  rw [n2, n3]
  constructor
  · constructor
    · exact upper (ZMod 2) 11 cnt2
    · intro m hm
      by_contra hlt
      have h10 := cnt2'
      exact lower (ZMod 2) m 1 (by omega) hm
  · constructor
    · exact upper (ZMod 3) 58 cnt3
    · intro m hm
      by_contra hlt
      have h57 := cnt3'
      exact lower (ZMod 3) m 1 (by omega) hm
