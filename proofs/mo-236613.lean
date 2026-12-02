import OMAStatements.S_mo_236613
import Mathlib

namespace OMA.Aux236613
open SimpleGraph

lemma single_ok {V : Type} (G : SimpleGraph V) (v : V) (h : ℕ) :
    (G.singletonSubgraph v).coe.IsTree ∧ ∃ r : (G.singletonSubgraph v).verts,
      ∀ x : (G.singletonSubgraph v).verts, (G.singletonSubgraph v).coe.edist r x ≤ h := by
  refine ⟨SimpleGraph.IsTree.coe_singletonSubgraph G v, ⟨⟨v, rfl⟩, ?_⟩⟩
  rintro ⟨x, hx⟩
  have hx' : x = v := hx
  subst hx'
  rw [SimpleGraph.edist_self]
  exact zero_le

lemma pair_ok {V : Type} (G : SimpleGraph V) {v w : V} (hvw : G.Adj v w) :
    (G.subgraphOfAdj hvw).coe.IsTree ∧ ∃ r : (G.subgraphOfAdj hvw).verts,
      ∀ x : (G.subgraphOfAdj hvw).verts, (G.subgraphOfAdj hvw).coe.edist r x ≤ (1 : ℕ) := by
  refine ⟨SimpleGraph.IsTree.coe_subgraphOfAdj hvw, ⟨⟨v, Or.inl rfl⟩, ?_⟩⟩
  rintro ⟨x, hx⟩
  rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
  rcases hx with hx | hx
  · right
    exact Subtype.ext hx.symm
  · left
    have hx' : x = w := hx
    subst hx'
    show (G.subgraphOfAdj hvw).Adj v x
    simp

end OMA.Aux236613

theorem OMA.solution : type_of% @OMA.S_mo_236613.main := by
  intro V G vs es hvs hes
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro H hH
    unfold OMA.S_mo_236613.edgeCover at hH
    rw [List.mem_append, List.mem_map, List.mem_map] at hH
    rcases hH with ⟨v, _, rfl⟩ | ⟨e, _, rfl⟩
    · exact OMA.Aux236613.single_ok G v 1
    · exact OMA.Aux236613.pair_ok G e.property
  · intro v
    refine ⟨G.singletonSubgraph v, ?_, rfl⟩
    unfold OMA.S_mo_236613.edgeCover
    exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hvs v, rfl⟩)
  · intro v w hadj
    unfold OMA.S_mo_236613.edgeCover
    rcases hes v w hadj with h | h
    · refine ⟨G.subgraphOfAdj hadj,
        List.mem_append_right _ (List.mem_map.mpr ⟨⟨(v, w), hadj⟩, h, rfl⟩), ?_⟩
      simp
    · refine ⟨G.subgraphOfAdj hadj.symm,
        List.mem_append_right _ (List.mem_map.mpr ⟨⟨(w, v), hadj.symm⟩, h, rfl⟩), ?_⟩
      simp
  · simp [OMA.S_mo_236613.edgeCover]
  · constructor
    · rintro ⟨L, hL1, hL2, hL3⟩
      rw [eq_bot_iff]
      intro v w hadj
      exfalso
      obtain ⟨H, hH, hHadj⟩ := hL3 v w hadj
      obtain ⟨_, r, hr⟩ := hL1 H hH
      have hv := hr ⟨v, H.edge_vert hHadj⟩
      have hw := hr ⟨w, H.edge_vert hHadj.symm⟩
      rw [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at hv hw
      have hvw : v = w := congrArg Subtype.val (hv.symm.trans hw)
      exact hadj.ne hvw
    · intro hG
      refine ⟨vs.map G.singletonSubgraph, ?_, ?_, ?_⟩
      · intro H hH
        rw [List.mem_map] at hH
        obtain ⟨v, _, rfl⟩ := hH
        exact OMA.Aux236613.single_ok G v 0
      · intro v
        exact ⟨G.singletonSubgraph v, List.mem_map.mpr ⟨v, hvs v, rfl⟩, rfl⟩
      · intro v w hadj
        simp [hG] at hadj
