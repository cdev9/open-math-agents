import OMAStatements.S_mo_243099
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_243099.main := by
  refine ⟨-1, 1, !![0, -1; 1, 0], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    simp [Matrix.one_apply_ne hij]
  · exact Matrix.isSymm_one
  · have hdet : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      simp [Matrix.det_fin_two]
    rw [hdet]
    exact isUnit_one
  · apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨H, hH⟩
    have h1 : -((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * H * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹)
        - (-1 : Matrix (Fin 2) (Fin 2) ℝ) * H * 1 = 0 := by
      simp
    have h2 : (-1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1
        - (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = -1 - 1 := by
      simp
    rw [h1, h2] at hH
    have h00 := congrFun (congrFun hH 0) 0
    rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq, Matrix.zero_apply] at h00
    norm_num at h00
