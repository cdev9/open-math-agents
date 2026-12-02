import OMAStatements.S_mo_489410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_489410.main := by
  have e3 : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 1 1 1 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]
  have e1 : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 1 0 1 =
      Matrix.single 0 0 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have e2 : (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 0 1 1 =
      Matrix.single 1 1 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  constructor
  · intro ψ h
    have d1 : (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.single 0 0 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.single, Matrix.diagonal]
    have d2 : (Matrix.diagonal ![0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.single 1 1 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.single, Matrix.diagonal]
    have h1 : ψ (Matrix.single 0 0 1) = 1 := by rw [← d1]; exact h 1 0
    have h2 : ψ (Matrix.single 1 1 1) = 0 := by rw [← d2]; exact h 0 1
    have h3 : ψ (Matrix.single 0 1 1) * ψ (Matrix.single 1 0 1) = 1 := by
      rw [← map_mul, e1, h1]
    have h4 : ψ (Matrix.single 1 0 1) * ψ (Matrix.single 0 1 1) = 0 := by
      rw [← map_mul, e2, h2]
    rw [mul_comm] at h4
    rw [h4] at h3
    exact zero_ne_one h3
  · intro π h
    have h1 : π (Matrix.single 0 0 1) = 1 := h 1
    have h3 : π (Matrix.single 0 1 1) * π (Matrix.single 1 0 1) = 1 := by
      rw [← map_mul, e1, h1]
    have h4 : π (Matrix.single 1 0 1) * π (Matrix.single 0 1 1) = π (Matrix.single 1 1 1) := by
      rw [← map_mul, e2]
    have h5 : π (Matrix.single 0 0 1) * π (Matrix.single 1 1 1) = 0 := by
      rw [← map_mul, e3, map_zero]
    rw [h1, one_mul, ← h4, mul_comm, h3] at h5
    exact one_ne_zero h5
