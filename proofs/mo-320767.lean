import OMAStatements.S_mo_320767
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320767.main := by
  have m1 : max (0 : ℝ) (1 + 1 / 10) = 1 + 1 / 10 := max_eq_right (by norm_num)
  have m2 : max (0 : ℝ) (1 - 1 / 10) = 1 - 1 / 10 := max_eq_right (by norm_num)
  have m3 : max (0 : ℝ) (-1 + 1 / 10 * -1) = 0 := max_eq_left (by norm_num)
  have m4 : max (0 : ℝ) (-1 - 1 / 10 * -1) = 0 := max_eq_left (by norm_num)
  have m5 : max (0 : ℝ) 1 = 1 := max_eq_right (by norm_num)
  have m6 : max (0 : ℝ) (-1) = 0 := max_eq_left (by norm_num)
  refine ⟨ContinuousLinearMap.id ℝ _, (1 / 10 : ℝ) • ContinuousLinearMap.id ℝ _,
    (1 / 10 : ℝ) • ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)),
    ((1 : ℝ), (-1 : ℝ)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContinuousLinearMap.norm_id
  · simp [Prod.norm_def]
  · rw [norm_smul, ContinuousLinearMap.norm_id]
    norm_num
  · rw [norm_smul, ContinuousLinearMap.opNorm_prod, ContinuousLinearMap.norm_id]
    simp [Prod.norm_def, max_def] <;> norm_num
  · norm_num [OMA.S_mo_320767.symmetricError, OMA.S_mo_320767.relu, Prod.norm_def, max_def]
  · norm_num [OMA.S_mo_320767.symmetricError, OMA.S_mo_320767.relu, Prod.norm_def, max_def]
