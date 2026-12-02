import OMAStatements.S_mo_440333
import Mathlib

namespace OMA.Aux440333

open OMA.S_mo_440333

noncomputable def f0 : ℕ → ℝ := fun n => if n = 0 then 1 else 0

lemma f0_ne {n : ℕ} (hn : n ≠ 0) : f0 n = 0 := by
  unfold f0
  rw [if_neg hn]

lemma f0_zero : f0 0 = 1 := by
  unfold f0
  rw [if_pos rfl]

lemma Hf0 : H f0 = f0 := by
  funext s
  unfold H
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    exact f0_ne (by omega)

lemma iter (k : ℕ) : H^[k] f0 = f0 := Function.iterate_fixed Hf0 k

lemma supp : (Function.support f0).Finite := by
  apply Set.Finite.subset (Set.finite_singleton 0)
  intro n hn
  rw [Function.mem_support] at hn
  by_contra h
  exact hn (f0_ne h)

end OMA.Aux440333

open OMA.S_mo_440333 OMA.Aux440333 in
theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  constructor
  · intro h
    have h1 := h f0 supp 3 (by norm_num) 0
    rw [iter, tsum_eq_single 0] at h1
    · rw [f0_zero] at h1
      norm_num [Nat.choose, f0_zero] at h1
    · intro n hn
      rw [f0_ne (by omega)]
      ring
  · intro h
    have h1 := h f0 supp
    rw [iter, iter, Hf0, tsum_eq_single 0] at h1
    · rw [f0_zero] at h1
      norm_num at h1
    · intro n hn
      rw [f0_ne hn]
      ring
