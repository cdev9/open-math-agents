import OMAStatements.S_mo_412537
import Mathlib

namespace OMA.Aux412537

theorem refl_exists (a b c : ℝ) : ∃ H : Matrix (Fin 3) (Fin 3) ℝ,
    H * H.transpose = 1 ∧ H.det = -1 ∧ H.mulVec ![a, b, c] = ![a, b, c] := by
  by_cases h : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha
    subst hb
    refine ⟨!![-1, 0, 0; 0, 1, 0; 0, 0, 1], ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three]
    · funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · have hs : a ^ 2 + b ^ 2 ≠ 0 := h
    refine ⟨!![1 - 2 * b ^ 2 / (a ^ 2 + b ^ 2), 2 * a * b / (a ^ 2 + b ^ 2), 0;
              2 * a * b / (a ^ 2 + b ^ 2), 1 - 2 * a ^ 2 / (a ^ 2 + b ^ 2), 0;
              0, 0, 1], ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring
    · simp [Matrix.det_fin_three] <;> field_simp <;> ring
    · funext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring

end OMA.Aux412537

theorem OMA.solution : type_of% @OMA.S_mo_412537.main := by
  intro S hS A hA x hx
  rw [Matrix.mem_orthogonalGroup_iff] at hA
  have hdet : A.det = 1 ∨ A.det = -1 := by
    have h := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact mul_self_eq_one_iff.mp h
  rcases hdet with hd | hd
  · have hA' : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      exact hA
    have hSO : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      exact ⟨hA', hd⟩
    exact hS A hSO x hx
  · have hx3 : x = ![x 0, x 1, x 2] := by
      funext i
      fin_cases i <;> rfl
    obtain ⟨H, hH1, hH2, hH3⟩ := OMA.Aux412537.refl_exists (x 0) (x 1) (x 2)
    rw [← hx3] at hH3
    have hB : A * H ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.transpose_mul, ← mul_assoc, mul_assoc A, hH1, mul_one, hA]
      · rw [Matrix.det_mul, hd, hH2]
        norm_num
    have h := hS (A * H) hB x hx
    rw [← Matrix.mulVec_mulVec, hH3] at h
    exact h
