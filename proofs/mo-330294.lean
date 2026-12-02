import OMAStatements.S_mo_330294
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330294.main := by
  constructor
  · intro ε hε
    have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have hε' : ((ε : ℂ) / 2) ≠ 0 := div_ne_zero hε0 two_ne_zero
    refine ⟨!![(ε : ℂ) / 2, 0; 0, 1], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      simpa using hε0
    · have hinv : (!![(ε : ℂ) / 2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹
          = !![2 / (ε : ℂ), 0; 0, 1] := by
        apply Matrix.inv_eq_right_inv
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hε0]
      rw [hinv]
      have hcalc : !![(ε : ℂ) / 2, 0; 0, 1] * OMA.S_mo_330294.B * !![2 / (ε : ℂ), 0; 0, 1] - 1
          = !![0, (ε : ℂ) / 2; 0, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [OMA.S_mo_330294.B, Matrix.mul_apply, Fin.sum_univ_two, hε0]
      rw [hcalc]
      have hnorm : ‖(ε : ℂ) / 2‖ = ε / 2 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
        simp
      intro i j
      fin_cases i <;> fin_cases j
      · simpa using hε
      · show ‖(ε : ℂ) / 2‖ < ε
        rw [hnorm]
        linarith
      · simpa using hε
      · simpa using hε
  · rintro ⟨A, hA, h⟩
    have h2 : A * OMA.S_mo_330294.B = A := by
      have h3 : A * OMA.S_mo_330294.B * A⁻¹ * A = 1 * A := by rw [h]
      rwa [Matrix.nonsing_inv_mul_cancel_right _ _ hA, one_mul] at h3
    have h4 : OMA.S_mo_330294.B = 1 := by
      have h5 : A⁻¹ * (A * OMA.S_mo_330294.B) = A⁻¹ * A := by rw [h2]
      rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul] at h5
    have h6 := congrFun (congrFun h4 0) 1
    simp [OMA.S_mo_330294.B] at h6
