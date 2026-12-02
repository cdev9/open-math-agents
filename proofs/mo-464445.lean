import OMAStatements.S_mo_464445
import Mathlib

namespace OMA.Aux464445

open OMA.S_mo_464445

lemma deg_symmDiff {V : Type} [DecidableEq V] (A B : Finset (Sym2 V)) (v : V) :
    deg (symmDiff A B) v
      + 2 * ((A.filter (fun e => v ∈ e)) ∩ (B.filter (fun e => v ∈ e))).card
      = deg A v + deg B v := by
  unfold deg
  have hfil : (symmDiff A B).filter (fun e => v ∈ e)
      = symmDiff (A.filter (fun e => v ∈ e)) (B.filter (fun e => v ∈ e)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hfil]
  generalize A.filter (fun e => v ∈ e) = S
  generalize B.filter (fun e => v ∈ e) = T
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  have h3 : (symmDiff S T).card = (S \ T).card + (T \ S).card := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  rw [Finset.inter_comm T S] at h2
  omega

end OMA.Aux464445

theorem OMA.solution : type_of% @OMA.S_mo_464445.main := by
  intro V _ _ G _
  have hsub : ∀ A B : Finset (Sym2 V), A ⊆ G.edgeFinset → B ⊆ G.edgeFinset →
      symmDiff A B ⊆ G.edgeFinset := by
    intro A B hA hB e he
    rcases Finset.mem_symmDiff.mp he with ⟨h, _⟩ | ⟨h, _⟩
    · exact hA h
    · exact hB h
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_464445.IsEvenSub
    refine ⟨Finset.empty_subset _, fun v => ?_⟩
    simp [OMA.S_mo_464445.deg]
  · intro A B hA hB
    unfold OMA.S_mo_464445.IsEvenSub at hA hB ⊢
    refine ⟨hsub A B hA.1 hB.1, fun v => ?_⟩
    have h := OMA.Aux464445.deg_symmDiff A B v
    have ha := Nat.even_iff.mp (hA.2 v)
    have hb := Nat.even_iff.mp (hB.2 v)
    rw [Nat.even_iff]
    omega
  · intro O hO
    unfold OMA.S_mo_464445.IsOddSub at hO
    refine ⟨?_, ?_, ?_⟩
    · intro F hF
      have hF' : F ⊆ G.edgeFinset ∧ ∀ v, Even (OMA.S_mo_464445.deg F v) := hF
      show OMA.S_mo_464445.IsOddSub G (symmDiff O F)
      unfold OMA.S_mo_464445.IsOddSub
      refine ⟨hsub O F hO.1 hF'.1, fun v => ?_⟩
      have h := OMA.Aux464445.deg_symmDiff O F v
      have ha := Nat.odd_iff.mp (hO.2 v)
      have hb := Nat.even_iff.mp (hF'.2 v)
      rw [Nat.odd_iff]
      omega
    · intro F₁ _ F₂ _ h
      have h' : symmDiff O F₁ = symmDiff O F₂ := h
      calc F₁ = symmDiff O (symmDiff O F₁) := (symmDiff_symmDiff_cancel_left O F₁).symm
        _ = symmDiff O (symmDiff O F₂) := by rw [h']
        _ = F₂ := symmDiff_symmDiff_cancel_left O F₂
    · intro F' hF'
      have hF2 : F' ⊆ G.edgeFinset ∧ ∀ v, Odd (OMA.S_mo_464445.deg F' v) := hF'
      refine ⟨symmDiff O F', ?_, symmDiff_symmDiff_cancel_left O F'⟩
      show OMA.S_mo_464445.IsEvenSub G (symmDiff O F')
      unfold OMA.S_mo_464445.IsEvenSub
      refine ⟨hsub O F' hO.1 hF2.1, fun v => ?_⟩
      have h := OMA.Aux464445.deg_symmDiff O F' v
      have ha := Nat.odd_iff.mp (hO.2 v)
      have hb := Nat.odd_iff.mp (hF2.2 v)
      rw [Nat.even_iff]
      omega
