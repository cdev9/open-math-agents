import OMAStatements.S_mo_320497
import Mathlib

namespace OMA.Aux320497

theorem z2_ne (a b : ZMod 2) (h : a ≠ b) : a + 1 = b := by
  revert a b; decide

theorem z2_ne' (a : ZMod 2) : a ≠ a + 1 := by
  revert a; decide

def e (n : ℕ) (x : Fin n → ZMod 2) : (Fin n → ZMod 2) ≃ Finset (Fin n) where
  toFun y := Finset.univ.filter (fun i => x i ≠ y i)
  invFun s := fun i => if i ∈ s then x i + 1 else x i
  left_inv := by
    intro y
    funext i
    by_cases h : x i = y i
    · simp [h]
    · simp [h, z2_ne _ _ h]
  right_inv := by
    intro s
    ext i
    by_cases h : i ∈ s
    · simp [h, z2_ne']
    · simp [h]

theorem count (n k : ℕ) :
    (Finset.univ.filter (fun s : Finset (Fin n) => s.card ≤ k)).card =
      ∑ i ∈ Finset.range (k + 1), n.choose i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (k + 1))]
  · apply Finset.sum_congr rfl
    intro i hi
    have hset : (Finset.univ.filter (fun s : Finset (Fin n) => s.card ≤ k)).filter
        (fun a => a.card = i) = Finset.powersetCard i Finset.univ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      rw [Finset.mem_range] at hi
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨by omega, h⟩
    rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro s hs
    simp at hs ⊢
    omega

end OMA.Aux320497

open OMA.Aux320497 in
theorem OMA.solution : type_of% @OMA.S_mo_320497.main := by
  intro n k x
  rw [← count n k]
  apply Finset.card_bij (fun y _ => e n x y)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy
  · intro a _ b _ h
    exact (e n x).injective h
  · intro s hs
    refine ⟨(e n x).symm s, ?_, (e n x).apply_symm_apply s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    show ((e n x) ((e n x).symm s)).card ≤ k
    rw [Equiv.apply_symm_apply]; exact hs
