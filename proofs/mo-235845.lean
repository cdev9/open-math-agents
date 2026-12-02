import OMAStatements.S_mo_235845
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_235845.main := by
  intro α center radius hα hdist huniq r q β center'
  have hq : q = (minpoly ℚ α).comp (X - C r) := rfl
  have hβ : β = α + (r : ℂ) := rfl
  have hc : center' = center + (r : ℂ) := rfl
  clear_value q β center'
  subst hq hβ hc
  have hr : (r : ℂ) = algebraMap ℚ ℂ r := (eq_ratCast (algebraMap ℚ ℂ) r).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply add_mem
    · exact IntermediateField.mem_adjoin_simple_self ℚ α
    · rw [hr]
      exact IntermediateField.algebraMap_mem _ r
  · rw [hr, minpoly.add_algebraMap]
  · rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  · rw [dist_add_right]
    exact hdist
  · intro z hz hroot
    have h1 : aeval (z - (r : ℂ)) (minpoly ℚ α) = 0 := by
      rw [aeval_comp] at hroot
      simpa using hroot
    have h2 : dist (z - (r : ℂ)) center < radius := by
      have h3 : dist (z - (r : ℂ)) center = dist z (center + (r : ℂ)) := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        ring
      rw [h3]
      exact hz
    have h4 := huniq _ h2 h1
    rw [← h4]
    ring
