import OMAStatements.S_arxiv_2206_04152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04152.main := by
  intro G _ A₁ S₀ S₁ hsub hS₀ hS₁ hfin
  classical
  haveI : Finite (G ⧸ A₁) := inferInstance
  haveI := Fintype.ofFinite (G ⧸ A₁)
  have hl : ∀ g : G, ∃ l : List G, (∀ x ∈ l, x ∈ S₀ ∨ x⁻¹ ∈ S₀) ∧ l.prod = g := by
    intro g
    have hx : g ∈ Submonoid.closure ((S₀ : Set G) ∪ (S₀ : Set G)⁻¹) := by
      rw [← Subgroup.closure_toSubmonoid, Subgroup.mem_toSubmonoid, hS₀]
      exact Subgroup.mem_top g
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    refine ⟨l, fun x hx => ?_, rfl⟩
    rcases hl x hx with h | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_inv.mp h)
  choose L hL1 hL2 using hl
  refine ⟨Finset.univ.sup (fun q : G ⧸ A₁ => (L (Quotient.out q)).length), ?_⟩
  intro v w
  refine ⟨L (Quotient.out (QuotientGroup.mk (v⁻¹ * w) : G ⧸ A₁)), hL1 _,
    Finset.le_sup (f := fun q : G ⧸ A₁ => (L (Quotient.out q)).length)
      (Finset.mem_univ (QuotientGroup.mk (v⁻¹ * w) : G ⧸ A₁)), ?_⟩
  rw [hL2]
  have h1 : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk (v⁻¹ * w) : G ⧸ A₁)) : G ⧸ A₁)
      = QuotientGroup.mk (v⁻¹ * w) := QuotientGroup.out_eq' _
  rw [QuotientGroup.eq] at h1
  refine ⟨w⁻¹ * v * Quotient.out (QuotientGroup.mk (v⁻¹ * w) : G ⧸ A₁), ?_, by group⟩
  have h2 : w⁻¹ * v * Quotient.out (QuotientGroup.mk (v⁻¹ * w) : G ⧸ A₁)
      = ((Quotient.out (QuotientGroup.mk (v⁻¹ * w) : G ⧸ A₁))⁻¹ * (v⁻¹ * w))⁻¹ := by group
  rw [h2]
  exact A₁.inv_mem h1
