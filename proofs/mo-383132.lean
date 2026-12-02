import OMAStatements.S_mo_383132
import Mathlib

open Matrix Unitary

theorem OMA.solution : type_of% @OMA.S_mo_383132.main := by
  intro n A hA s hs h U d B
  have hd : ∀ i, 0 < d i := by
    intro i
    show 0 < OMA.S_mo_383132.pooled s h.eigenvalues i
    unfold OMA.S_mo_383132.pooled
    split_ifs with hi
    · apply div_pos
      · exact Finset.sum_pos (fun j _ => hA.eigenvalues_pos j) hs
      · exact_mod_cast Finset.card_pos.mpr hs
    · exact hA.eigenvalues_pos i
  refine ⟨?_, ?_, ?_⟩
  · show (conjStarAlgAut ℝ _ U (diagonal d)).PosDef
    simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star]
    rw [Unitary.isUnit_coe.posDef_star_right_conjugate_iff, posDef_diagonal_iff]
    exact hd
  · intro i hi j hj
    show OMA.S_mo_383132.pooled s h.eigenvalues i = OMA.S_mo_383132.pooled s h.eigenvalues j
    unfold OMA.S_mo_383132.pooled
    rw [if_pos hi, if_pos hj]
  · have hAeq : A = conjStarAlgAut ℝ _ U (diagonal (RCLike.ofReal ∘ h.eigenvalues)) :=
      h.spectral_theorem
    have e : B - A = conjStarAlgAut ℝ _ U (diagonal d) -
        conjStarAlgAut ℝ _ U (diagonal (RCLike.ofReal ∘ h.eigenvalues)) :=
      congrArg (fun M => conjStarAlgAut ℝ _ U (diagonal d) - M) hAeq
    rw [e, ← map_sub, ← map_mul, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul]
    simp [pow_two]
