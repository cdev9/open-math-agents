import OMAStatements.S_mo_129392
import Mathlib

open MeasureTheory

namespace OMA.Aux129392

lemma U_fix (x : OMA.S_mo_129392.L2Z) (h : OMA.S_mo_129392.U x = x) : x = 0 := by
  have h1 : ∀ n : ℤ, x (n - 1) = x n := by
    intro n
    have h0 := congrArg (fun y : OMA.S_mo_129392.L2Z => (y : ∀ _ : ℤ, ℂ) n) h
    exact h0
  have h2 : ∀ n : ℤ, x n = x 0 := by
    intro n
    refine Int.induction_on n rfl ?_ ?_
    · intro i ih
      have h3 := h1 ((i : ℤ) + 1)
      rw [add_sub_cancel_right] at h3
      exact h3.symm.trans ih
    · intro i ih
      exact (h1 (-(i : ℤ))).trans ih
  have hs := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num)] at hs
  have hs' : Summable (fun _ : ℤ => ‖x 0‖ ^ (2 : ENNReal).toReal) := by
    refine hs.congr ?_
    intro n
    rw [h2 n]
  have h0 := (summable_const_iff _).mp hs'
  have hx0 : x 0 = 0 := by
    have hn : ‖x 0‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖x 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have hp := Real.rpow_pos_of_pos hpos (2 : ENNReal).toReal
      linarith
    exact norm_eq_zero.mp hn
  apply lp.ext
  funext n
  rw [h2 n, hx0]
  simp

end OMA.Aux129392

theorem OMA.solution : type_of% @OMA.S_mo_129392.main := by
  intro α _ hex
  obtain ⟨W, hW⟩ := hex
  have h2 : ((Lp.const 2 (volume : Measure (AddCircle (1 : ℝ))) (1 : ℂ) :
      OMA.S_mo_129392.L2T) : AddCircle (1 : ℝ) → ℂ) =ᵐ[volume] Function.const _ (1 : ℂ) :=
    Lp.coeFn_const _ _ _
  have hVc : OMA.S_mo_129392.V α (Lp.const 2 volume (1 : ℂ)) = Lp.const 2 volume (1 : ℂ) := by
    unfold OMA.S_mo_129392.V
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving
      (Lp.const 2 (volume : Measure (AddCircle (1 : ℝ))) (1 : ℂ))
      (measurePreserving_add_right volume ((α : AddCircle (1 : ℝ))))
    have h3 := (measurePreserving_add_right (volume : Measure (AddCircle (1 : ℝ)))
      ((α : AddCircle (1 : ℝ)))).quasiMeasurePreserving.ae_eq_comp h2
    exact h1.trans (h3.trans h2.symm)
  have hUx : OMA.S_mo_129392.U (W.symm (Lp.const 2 volume (1 : ℂ)))
      = W.symm (Lp.const 2 volume (1 : ℂ)) := by
    apply W.injective
    rw [hW]
    simp [hVc]
  have hx0 := OMA.Aux129392.U_fix _ hUx
  have hc0 : (Lp.const 2 (volume : Measure (AddCircle (1 : ℝ))) (1 : ℂ) :
      OMA.S_mo_129392.L2T) = 0 := by
    have h5 : W (W.symm (Lp.const 2 volume (1 : ℂ))) = Lp.const 2 volume (1 : ℂ) := by simp
    rw [hx0, map_zero] at h5
    exact h5.symm
  have h4 : ((Lp.const 2 (volume : Measure (AddCircle (1 : ℝ))) (1 : ℂ) :
      OMA.S_mo_129392.L2T) : AddCircle (1 : ℝ) → ℂ) =ᵐ[volume] 0 := by
    rw [hc0]
    exact Lp.coeFn_zero _ _ _
  have h5 : ∀ᵐ t ∂(volume : Measure (AddCircle (1 : ℝ))), False := by
    filter_upwards [h2, h4] with t ht1 ht2
    rw [ht1] at ht2
    simp at ht2
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h5
  have h6 := AddCircle.measure_univ (1 : ℝ)
  rw [h5] at h6
  simp at h6
