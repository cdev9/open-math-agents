import OMAStatements.S_mo_201773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201773.main := by
  intro X _ _ x
  have hmem : ∀ Z : Set X, Z ∈ irreducibleComponents X ↔
      Maximal (fun s : Set X => IsClosed s ∧ IsIrreducible s) Z := by
    intro Z
    rw [irreducibleComponents_eq_maximals_closed]
    rfl
  constructor
  · intro hirr
    refine ⟨connectedComponent x, ?_, mem_connectedComponent, ?_⟩
    · rw [hmem]
      refine ⟨⟨isClosed_connectedComponent, hirr⟩, ?_⟩
      intro t ht hle
      exact ht.2.isConnected.isPreconnected.subset_connectedComponent (hle mem_connectedComponent)
    · intro W hW hne
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hcon
      obtain ⟨y, hyW, hyZ⟩ := Set.nonempty_iff_ne_empty.mpr hcon
      have hW' := (hmem W).mp hW
      have hsub : W ⊆ connectedComponent x := by
        rw [connectedComponent_eq hyZ]
        exact hW'.1.2.isConnected.isPreconnected.subset_connectedComponent hyW
      have hsub2 : connectedComponent x ⊆ W :=
        hW'.2 ⟨isClosed_connectedComponent, hirr⟩ hsub
      exact hne (Set.Subset.antisymm hsub hsub2)
  · rintro ⟨Z, hZ, hxZ, hdisj⟩
    have hZ' := (hmem Z).mp hZ
    have hfin : (irreducibleComponents X).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    have hcompl : Zᶜ = ⋃₀ (irreducibleComponents X \ {Z}) := by
      ext y
      constructor
      · intro hy
        have hyU : y ∈ ⋃₀ irreducibleComponents X := by
          rw [sUnion_irreducibleComponents]
          trivial
        obtain ⟨W, hW, hyW⟩ := hyU
        refine ⟨W, ⟨hW, ?_⟩, hyW⟩
        intro hWZ
        rw [Set.mem_singleton_iff] at hWZ
        exact hy (hWZ ▸ hyW)
      · rintro ⟨W, ⟨hW, hWZ⟩, hyW⟩ hyZ
        exact Set.disjoint_left.mp (hdisj W hW hWZ) hyW hyZ
    have hclosed : IsClosed (Zᶜ) := by
      rw [hcompl, Set.sUnion_eq_biUnion]
      exact (hfin.subset Set.sdiff_subset).isClosed_biUnion
        (fun W hW => isClosed_of_mem_irreducibleComponents W hW.1)
    have hopen : IsOpen Z := by simpa using hclosed.isOpen_compl
    have hclopen : IsClopen Z := ⟨hZ'.1.1, hopen⟩
    have heq : connectedComponent x = Z :=
      Set.Subset.antisymm (hclopen.connectedComponent_subset hxZ)
        (hZ'.1.2.isConnected.isPreconnected.subset_connectedComponent hxZ)
    rw [heq]
    exact hZ'.1.2
