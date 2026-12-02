import OMAStatements.S_mo_469845
import Mathlib

namespace OMA.Aux469845

open SimpleGraph

def emb (V : Type) (n : ℕ) : V ↪ V ⊕ Fin n := ⟨Sum.inl, Sum.inl_injective⟩

def bigG {V : Type} (G : SimpleGraph V) (n : ℕ) : SimpleGraph (V ⊕ Fin n) :=
  G.map (emb V n)

theorem adj_inl {V : Type} {G : SimpleGraph V} {n : ℕ} {x y : V ⊕ Fin n}
    (h : (bigG G n).Adj x y) : ∃ u, x = Sum.inl u := by
  rw [bigG, SimpleGraph.map_adj] at h
  obtain ⟨u, v, _, hu, _⟩ := h
  exact ⟨u, hu.symm⟩

theorem bigG_emb {V : Type} (G : SimpleGraph V) (n : ℕ) : Nonempty (G ↪g bigG G n) :=
  ⟨SimpleGraph.Embedding.map (emb V n) G⟩

theorem supp_adj {W : Type} (H : SimpleGraph W) {u v : W} (p : H.Walk u v) :
    ∀ x ∈ p.support, x = v ∨ ∃ y, H.Adj x y := by
  induction p with
  | nil =>
    intro x hx
    left
    simpa using hx
  | cons h p ih =>
    intro x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · right
      exact ⟨_, h⟩
    · exact ih x hx

theorem cyc_supp {V : Type} {G : SimpleGraph V} {n : ℕ} {v : V ⊕ Fin n}
    (w : (bigG G n).Walk v v) (hw : w.IsCycle) :
    ∀ x ∈ w.support, ∃ u, x = Sum.inl u := by
  have hv : (bigG G n).Adj v w.snd := SimpleGraph.Walk.adj_snd hw.not_nil
  intro x hx
  rcases supp_adj _ w x hx with rfl | ⟨y, hy⟩
  · exact adj_inl hv
  · exact adj_inl hy

theorem list_inl {V : Type} {n : ℕ} : ∀ l : List (V ⊕ Fin n), (∀ x ∈ l, ∃ u, x = Sum.inl u) →
    l = (l.filterMap Sum.getLeft?).map Sum.inl := by
  intro l
  induction l with
  | nil =>
    intro _
    rfl
  | cons a l ih =>
    intro h
    obtain ⟨u, rfl⟩ := h a (by simp)
    have hthis := ih (fun x hx => h x (by simp [hx]))
    rw [List.filterMap_cons_some (Sum.getLeft?_inl), List.map_cons, ← hthis]

theorem len_bound {V : Type} [Fintype V] {G : SimpleGraph V} {n : ℕ} {v : V ⊕ Fin n}
    (w : (bigG G n).Walk v v) (hw : w.IsCycle) :
    (w.support.filterMap Sum.getLeft?).length ≤ Fintype.card V + 1 := by
  classical
  rw [SimpleGraph.Walk.support_eq_cons]
  have hnd : (w.support.tail.filterMap Sum.getLeft?).Nodup := by
    refine List.Nodup.filterMap ?_ hw.support_nodup
    intro a a' b hb hb'
    rw [Option.mem_def, Sum.getLeft?_eq_some_iff] at hb hb'
    rw [hb, hb']
  have h1 := hnd.length_le_card
  have h2 : ((v :: w.support.tail).filterMap Sum.getLeft?).length ≤
      (w.support.tail.filterMap Sum.getLeft?).length + 1 := by
    rw [List.filterMap_cons]
    split <;> simp
  omega

def Psi {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (c : OMA.S_mo_469845.RootedCycles (bigG G n)) :
    {l : List V // l.length ≤ Fintype.card V + 1} :=
  ⟨c.2.1.support.filterMap Sum.getLeft?, len_bound c.2.1 c.2.2⟩

theorem Psi_inj {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    Function.Injective (Psi G n) := by
  rintro ⟨v, w, hw⟩ ⟨v', w', hw'⟩ h
  have h0 : w.support.filterMap Sum.getLeft? = w'.support.filterMap Sum.getLeft? :=
    congrArg Subtype.val h
  have hs : w.support = w'.support := by
    calc w.support = (w.support.filterMap Sum.getLeft?).map Sum.inl :=
          list_inl _ (cyc_supp w hw)
      _ = (w'.support.filterMap Sum.getLeft?).map Sum.inl := by rw [h0]
      _ = w'.support := (list_inl _ (cyc_supp w' hw')).symm
  have hv : v = v' := by
    have hthis := hs
    rw [SimpleGraph.Walk.support_eq_cons w, SimpleGraph.Walk.support_eq_cons w'] at hthis
    exact (List.cons.inj hthis).1
  subst hv
  have hww := SimpleGraph.Walk.ext_support hs
  subst hww
  rfl

end OMA.Aux469845

theorem OMA.solution : type_of% @OMA.S_mo_469845.main := by
  intro V _ _ G
  classical
  have hfin : Finite {l : List V // l.length ≤ Fintype.card V + 1} :=
    (List.finite_length_le V (Fintype.card V + 1)).to_subtype
  refine ⟨Nat.card {l : List V // l.length ≤ Fintype.card V + 1},
    OMA.Aux469845.bigG G _, OMA.Aux469845.bigG_emb G _, ?_⟩
  have h1 := Nat.card_le_card_of_injective _ (OMA.Aux469845.Psi_inj G
    (Nat.card {l : List V // l.length ≤ Fintype.card V + 1}))
  have h2 : Fintype.card (V ⊕ Fin (Nat.card {l : List V // l.length ≤ Fintype.card V + 1})) =
      Fintype.card V + Nat.card {l : List V // l.length ≤ Fintype.card V + 1} := by
    simp
  omega
