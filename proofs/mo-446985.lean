import OMAStatements.S_mo_446985
import Mathlib

namespace OMA.Aux446985

open OMA.S_mo_446985

lemma pmm_of_period (ord c : List ℕ) (P : ℕ) (hP : 0 < P) (hper : run ord c P = some c)
    (hsmall : ∀ t < P, (run ord c t).isSome = true) : IsPMM ord c := by
  have hshift : ∀ t, run ord c (t + P) = run ord c t := by
    intro t
    induction t with
    | zero =>
      rw [Nat.zero_add]
      exact hper
    | succ t ih =>
      have e : t + 1 + P = (t + P) + 1 := by omega
      rw [e]
      show (run ord c (t + P)).bind (next ord) = (run ord c t).bind (next ord)
      rw [ih]
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h : t < P
    · exact hsmall t h
    · have e : t = (t - P) + P := by omega
      rw [e, hshift]
      exact ih (t - P) (by omega)

end OMA.Aux446985

open OMA.S_mo_446985 OMA.Aux446985 in
theorem OMA.solution : type_of% @OMA.S_mo_446985.main := by
  intro M hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · exact ⟨[2, 1], [2, 0], by decide, rfl,
      pmm_of_period _ _ 2 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[3, 1, 2, 4], [2, 0, 2, 1], by decide, rfl,
      pmm_of_period _ _ 6 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[1, 4, 3, 2, 5, 6], [1, 1, 2, 2, 0, 5], by decide, rfl,
      pmm_of_period _ _ 8 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨[1, 6, 3, 4, 5, 2, 7, 8], [0, 6, 3, 3, 2, 0, 2, 2], by decide, rfl,
      pmm_of_period _ _ 12 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
