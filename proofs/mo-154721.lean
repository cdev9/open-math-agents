import OMAStatements.S_mo_154721
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_154721.main := by
  intro p hp r hr f hdeg hf
  have hp2 : 2 ≤ p := hp.out.two_le
  have hone : (1 : ZMod p).val = 1 := ZMod.val_one p
  obtain ⟨g, hg⟩ : ∃ g : Polynomial (ZMod p),
      g = f.comp (Polynomial.X + Polynomial.C 1) - Polynomial.C r * f := ⟨_, rfl⟩
  have hgdeg : g.natDegree ≤ f.natDegree := by
    rw [hg]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (Polynomial.natDegree_C_mul_le _ _))
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have heval : ∀ x : ZMod p, g.eval x = f.eval (x + 1) - r * f.eval x := by
    intro x
    rw [hg]
    simp
  have hroot : ∀ x : ZMod p, x ≠ -1 → g.eval x = 0 := by
    intro x hx
    rw [heval, hf, hf]
    have hlt : x.val + 1 < p := by
      have h1 : x.val < p := ZMod.val_lt x
      by_contra hcon
      have h2 : x.val + 1 = p := by omega
      have h3 : ((x.val + 1 : ℕ) : ZMod p) = x + 1 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [h2, ZMod.natCast_self] at h3
      exact hx (eq_neg_of_add_eq_zero_left h3.symm)
    have hv : (x + 1).val = x.val + 1 := by
      rw [ZMod.val_add, hone, Nat.mod_eq_of_lt hlt]
    rw [hv, pow_succ]
    ring
  have hneg : g.eval (-1) ≠ 0 := by
    rw [heval, hf, hf]
    have h0 : ((-1 : ZMod p) + 1) = 0 := by ring
    rw [h0, ZMod.val_zero, pow_zero]
    have hv : (-1 : ZMod p).val + 1 = p := by
      have h1 : (-1 : ZMod p).val < p := ZMod.val_lt _
      have h3 : (((-1 : ZMod p).val + 1 : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring
      have h4 : p ∣ (-1 : ZMod p).val + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h3
      have h5 := Nat.le_of_dvd (Nat.succ_pos _) h4
      omega
    have h6 : r * r ^ (-1 : ZMod p).val = r := by
      rw [← pow_succ', hv, ZMod.pow_card]
    rw [h6]
    exact sub_ne_zero.mpr (Ne.symm hr)
  have hg0 : g ≠ 0 := by
    intro h
    rw [h] at hneg
    simp at hneg
  have hsub : (Finset.univ.erase (-1 : ZMod p)) ⊆ g.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg0]
    exact hroot x (Finset.ne_of_mem_erase hx)
  have hcard : p - 1 ≤ g.roots.toFinset.card := by
    have h9 := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at h9
  have h7 : g.roots.toFinset.card ≤ g.roots.card := Multiset.toFinset_card_le _
  have h8 : g.roots.card ≤ g.natDegree := Polynomial.card_roots' g
  omega
