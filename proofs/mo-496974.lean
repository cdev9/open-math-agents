import OMAStatements.S_mo_496974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hA hAA
  have hdet : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hA).2
  rw [Matrix.det_fin_two] at hdet
  have h00 := congrFun (congrFun hAA 0) 0
  have h01 := congrFun (congrFun hAA 0) 1
  have h10 := congrFun (congrFun hAA 1) 0
  have h11 := congrFun (congrFun hAA 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  have hs : A 0 0 * (A 0 0 + A 1 1) = 2 := by linear_combination h00 + hdet
  have hne : A 0 0 + A 1 1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs
    norm_num at hs
  have hb : A 0 1 = 0 := by
    have h : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination h01
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h hne
  have ha : A 0 0 * A 0 0 = 1 := by linear_combination h00 - A 1 0 * hb
  have had : A 0 0 * A 1 1 = 1 := by linear_combination hdet + A 1 0 * hb
  have hc : A 1 0 = 0 := by
    have h : A 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination h10
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h hne
  have ha0 : A 0 0 ≠ 0 := by
    intro h
    rw [h] at ha
    norm_num at ha
  have hd : A 1 1 = A 0 0 := mul_left_cancel₀ ha0 (had.trans ha.symm)
  rcases mul_self_eq_one_iff.mp ha with h | h
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, hd, h]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, hd, h]
