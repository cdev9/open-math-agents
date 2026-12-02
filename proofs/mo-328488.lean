import OMAStatements.S_mo_328488
import Mathlib

namespace OMA.Aux328488

def U0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, -2; 0, -1]

def U1 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, -1]

theorem hphase : OMA.S_mo_328488.phase 2 = -1 := by
  unfold OMA.S_mo_328488.phase
  have h : (2 * (Real.pi : ℂ) / ((2:ℕ):ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
    push_cast <;> ring
  rw [h, Complex.exp_pi_mul_I]

theorem hexp : Complex.exp ((Real.pi : ℂ) / ((1:ℝ):ℂ) * Complex.I) = -1 := by
  have h : ((Real.pi : ℂ) / ((1:ℝ):ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
    simp
  rw [h, Complex.exp_pi_mul_I]

theorem hsqrt : ((Real.sqrt ((2:ℕ):ℝ) : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem key (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M ^ 2 = (2:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ((Complex.exp ((Real.pi : ℂ) / ((1:ℝ):ℂ) * Complex.I) /
      ((Real.sqrt ((2:ℕ):ℝ) : ℝ) : ℂ)) • M) ^ 2 = 1 := by
  rw [smul_pow, hM, hexp, div_pow, hsqrt, smul_smul]
  norm_num

theorem hsq0 : U0 ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U0, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem hsq1 : U1 ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U1, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem hsum0 : (U0 + U1) ^ 2 = (2:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U0, U1, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem hsum1 : (U0 + (-1 : ℂ) • U1) ^ 2 = (2:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U0, U1, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

end OMA.Aux328488

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328488.main) := by
  intro h
  have hk : ∀ k : Fin 2, (![OMA.Aux328488.U0, OMA.Aux328488.U1] k) ^ 2 = 1 := by
    intro k
    fin_cases k
    · exact OMA.Aux328488.hsq0
    · exact OMA.Aux328488.hsq1
  have hl : ∀ l : Fin 2, ((Complex.exp ((Real.pi : ℂ) / ((1:ℝ):ℂ) * Complex.I) /
      ((Real.sqrt ((2:ℕ):ℝ) : ℝ) : ℂ)) •
      (∑ k : Fin 2, OMA.S_mo_328488.phase 2 ^ (k.val * l.val) •
        ![OMA.Aux328488.U0, OMA.Aux328488.U1] k)) ^ 2 = 1 := by
    intro l
    apply OMA.Aux328488.key
    rw [Fin.sum_univ_two, OMA.Aux328488.hphase]
    fin_cases l
    · simpa using OMA.Aux328488.hsum0
    · simpa using OMA.Aux328488.hsum1
  obtain ⟨P, hP1, hP2, hU1, hU2⟩ :=
    h 2 le_rfl 1 ![OMA.Aux328488.U0, OMA.Aux328488.U1] one_pos hk hl
  have hD : (Matrix.diagonal (fun j : Fin 2 => OMA.S_mo_328488.phase 2 ^ j.val)).conjTranspose =
      Matrix.diagonal (fun j : Fin 2 => OMA.S_mo_328488.phase 2 ^ j.val) := by
    rw [Matrix.diagonal_conjTranspose, OMA.Aux328488.hphase]
    congr 1
    funext j
    simp
  have hherm := congrArg Matrix.conjTranspose hU1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hD, ← mul_assoc, ← hU1] at hherm
  have h01 := congrFun (congrFun hherm 0) 1
  simp [OMA.Aux328488.U0, OMA.Aux328488.U1, Matrix.conjTranspose_apply] at h01
