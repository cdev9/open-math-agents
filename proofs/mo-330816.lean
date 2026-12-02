import OMAStatements.S_mo_330816
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330816.main := by
  intro X Y _ _
  refine ⟨?_, ?_⟩
  · intro f
    unfold OMA.S_mo_330816.IsSigmaHom
    refine ⟨rfl, rfl, fun S T => rfl, fun S T => rfl, fun S => rfl, fun s => ?_, fun s => ?_⟩
    · exact Set.preimage_iUnion
    · exact Set.preimage_iInter
  · intro φ hφ0
    unfold OMA.S_mo_330816.IsSigmaHom at hφ0
    obtain ⟨h0, h1, hU, hI, hC, hUn, hIn⟩ := hφ0
    have hmono : ∀ S T : Set Y, S ⊆ T → φ S ⊆ φ T := by
      intro S T hST
      have hT : φ T = φ S ∪ φ T := by
        rw [← hU, Set.union_eq_self_of_subset_left hST]
      rw [hT]
      exact Set.subset_union_left
    have hcover : ∀ x : X, ∃ y : Y, x ∈ φ {y} := by
      intro x
      rcases isEmpty_or_nonempty Y with hY | hY
      · exfalso
        have hE : (Set.univ : Set Y) = ∅ := Set.eq_empty_of_isEmpty _
        rw [hE, h0] at h1
        have hx : x ∈ (Set.univ : Set X) := Set.mem_univ x
        rw [← h1] at hx
        exact hx
      · obtain ⟨e, he⟩ := exists_surjective_nat Y
        have hun : (⋃ n, ({e n} : Set Y)) = Set.univ := by
          ext y
          obtain ⟨n, rfl⟩ := he y
          simp
        have hx : x ∈ φ (⋃ n, ({e n} : Set Y)) := by
          rw [hun, h1]
          exact Set.mem_univ x
        rw [hUn] at hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact ⟨e n, hn⟩
    choose f hf using hcover
    have hφ : ∀ S : Set Y, φ S = f ⁻¹' S := by
      intro S
      ext x
      constructor
      · intro hx
        by_contra hfx
        have hsub : ({f x} : Set Y) ⊆ Sᶜ := by
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          rw [hy]
          exact hfx
        have h1' : x ∈ φ Sᶜ := hmono {f x} Sᶜ hsub (hf x)
        rw [hC] at h1'
        exact h1' hx
      · intro hx
        have hsub : ({f x} : Set Y) ⊆ S := by
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          rw [hy]
          exact hx
        exact hmono {f x} S hsub (hf x)
    refine ⟨f, hφ, ?_⟩
    intro g hg
    funext x
    have hx : x ∈ g ⁻¹' {g x} := rfl
    rw [← hg, hφ] at hx
    have hx2 : f x ∈ ({g x} : Set Y) := hx
    exact (Set.mem_singleton_iff.mp hx2).symm
