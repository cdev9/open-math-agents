import OMAStatements.S_mo_341331
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_341331.main := by
  constructor
  · intro p hp n
    classical
    have hsub : OMA.S_mo_341331.hits p n ⊆
        (((p.roots.toFinset.image (fun r => ⌊r⌋₊)) ∪
          (p.roots.toFinset.image (fun r => ⌊r⌋₊ - 1)) : Finset ℕ) : Set ℕ) := by
      rintro k ⟨hk1, hkn, x, ⟨hx1, hx2⟩, hroot⟩
      have hxr : x ∈ p.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
        exact hroot
      have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg k) hx1
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases lt_or_eq_of_le hx2 with hlt | heq
      · left
        exact ⟨x, hxr, (Nat.floor_eq_iff hx0).mpr ⟨hx1, hlt⟩⟩
      · right
        refine ⟨x, hxr, ?_⟩
        have hx : x = ((k + 1 : ℕ) : ℝ) := heq.trans (Nat.cast_succ k).symm
        rw [hx, Nat.floor_natCast]
        omega
    have h1 : p.roots.toFinset.card ≤ p.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
    calc (OMA.S_mo_341331.hits p n).ncard
        ≤ ((((p.roots.toFinset.image (fun r => ⌊r⌋₊)) ∪
          (p.roots.toFinset.image (fun r => ⌊r⌋₊ - 1)) : Finset ℕ) : Set ℕ)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((p.roots.toFinset.image (fun r => ⌊r⌋₊)) ∪
          (p.roots.toFinset.image (fun r => ⌊r⌋₊ - 1))).card := Set.ncard_coe_finset _
      _ ≤ (p.roots.toFinset.image (fun r => ⌊r⌋₊)).card
          + (p.roots.toFinset.image (fun r => ⌊r⌋₊ - 1)).card := Finset.card_union_le _ _
      _ ≤ p.roots.toFinset.card + p.roots.toFinset.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 * p.natDegree := by omega
  · intro h
    have h1 := h (X - C 2) (X_sub_C_ne_zero 2) 2
    rw [natDegree_X_sub_C] at h1
    have hsub : ({1, 2} : Set ℕ) ⊆ OMA.S_mo_341331.hits (X - C (2 : ℝ)) 2 := by
      intro k hk
      rcases hk with rfl | rfl
      · exact ⟨le_refl _, by norm_num, 2, ⟨by norm_num, by norm_num⟩, by simp⟩
      · exact ⟨by norm_num, le_refl _, 2, ⟨by norm_num, by norm_num⟩, by simp⟩
    have hfin : (OMA.S_mo_341331.hits (X - C (2 : ℝ)) 2).Finite := by
      apply Set.Finite.subset (Set.finite_Iic 2)
      rintro k ⟨_, hk, _⟩
      exact hk
    have h2 := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_pair (by norm_num)] at h2
    omega
