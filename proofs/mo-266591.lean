import OMAStatements.S_mo_266591
import Mathlib

namespace OMA.Aux266591

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def T : ℕ → V → Finset V
  | 0, a => {a}
  | (n + 1), a => (G.neighborFinset a).biUnion (T n)

lemma card_T (h3 : ∀ w, G.degree w ≤ 3) : ∀ (n : ℕ) (a : V), (T G n a).card ≤ 3 ^ n := by
  intro n
  induction n with
  | zero =>
    intro a
    simp [T]
  | succ n ih =>
    intro a
    calc (T G (n + 1) a).card
        ≤ ∑ a' ∈ G.neighborFinset a, (T G n a').card := Finset.card_biUnion_le
      _ ≤ ∑ a' ∈ G.neighborFinset a, 3 ^ n := Finset.sum_le_sum (fun a' _ => ih a')
      _ = (G.neighborFinset a).card * 3 ^ n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 3 * 3 ^ n := Nat.mul_le_mul_right _ (h3 a)
      _ = 3 ^ (n + 1) := by ring

lemma mem_T : ∀ {a b : V} (p : G.Walk a b), b ∈ T G p.length a := by
  intro a b p
  induction p with
  | nil => simp [T]
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    exact Finset.mem_biUnion.mpr ⟨_, (G.mem_neighborFinset _ _).mpr h, ih⟩

end OMA.Aux266591

theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by
  intro V _ _ G _ D v h3 hD
  have hcover : (Finset.univ : Finset V)
      ⊆ (Finset.range (D + 1)).biUnion (fun i => OMA.Aux266591.T G i v) := by
    intro w _
    obtain ⟨p, hp⟩ := hD w
    exact Finset.mem_biUnion.mpr
      ⟨p.length, Finset.mem_range.mpr (by omega), OMA.Aux266591.mem_T G p⟩
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ ((Finset.range (D + 1)).biUnion (fun i => OMA.Aux266591.T G i v)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ i ∈ Finset.range (D + 1), (OMA.Aux266591.T G i v).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (D + 1), 3 ^ i :=
        Finset.sum_le_sum (fun i _ => OMA.Aux266591.card_T G h3 i v)
