import OMAStatements.S_mo_259813
import Mathlib

open Matrix Unitary in
theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n _ _ _ A B hA hB
  dsimp only
  have hB' := hB.isHermitian.spectral_theorem
  have hpos : ∀ i, 0 < hB.isHermitian.eigenvalues i := fun i => hB.eigenvalues_pos i
  generalize hB.isHermitian.eigenvalues = lam at hB' hpos ⊢
  generalize hB.isHermitian.eigenvectorUnitary = U at hB' ⊢
  have hUU1 : (star (U : Matrix n n ℝ)) * (U : Matrix n n ℝ) = 1 := Unitary.coe_star_mul_self U
  have hUU2 : (U : Matrix n n ℝ) * (star (U : Matrix n n ℝ)) = 1 := Unitary.coe_mul_star_self U
  have hMeq : Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star U) A
      = star (U : Matrix n n ℝ) * A * (U : Matrix n n ℝ) := by
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star]
  have hinj : Function.Injective (U : Matrix n n ℝ).mulVec := by
    intro x y h
    have h2 := congrArg (fun v => (star (U : Matrix n n ℝ)) *ᵥ v) h
    simpa [Matrix.mulVec_mulVec, hUU1] using h2
  have hMpos : (star (U : Matrix n n ℝ) * A * (U : Matrix n n ℝ)).PosDef :=
    hA.conjTranspose_mul_mul_same hinj
  have hMdiag : ∀ i, 0 < (star (U : Matrix n n ℝ) * A * (U : Matrix n n ℝ)) i i :=
    fun i => hMpos.diag_pos
  have htr : 0 < A.trace := hA.trace_pos
  have hsumM : ∑ i, (star (U : Matrix n n ℝ) * A * (U : Matrix n n ℝ)) i i = A.trace := by
    have h : (star (U : Matrix n n ℝ) * A * (U : Matrix n n ℝ)).trace = A.trace := by
      rw [Matrix.trace_mul_cycle, hUU2, Matrix.one_mul]
    exact h
  rw [Unitary.conjStarAlgAut_apply] at hB'
  have htrAB : (A * B).trace
      = ∑ i, (star (U : Matrix n n ℝ) * A * (U : Matrix n n ℝ)) i i * lam i := by
    have h1 : (A * B).trace
        = (star (U : Matrix n n ℝ) * A * (U : Matrix n n ℝ)
            * Matrix.diagonal (RCLike.ofReal ∘ lam : n → ℝ)).trace := by
      conv_lhs => rw [hB']
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    rw [h1]
    simp [Matrix.trace, Matrix.mul_diagonal]
  have hABpos : 0 < (A * B).trace := by
    rw [htrAB]
    exact Finset.sum_pos (fun i _ => mul_pos (hMdiag i) (hpos i)) Finset.univ_nonempty
  simp only [hMeq]
  refine ⟨fun i => div_pos (hMdiag i) htr, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div, hsumM]
    exact div_self htr.ne'
  · rw [htrAB, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · refine ⟨Matrix.diagonal (fun _ => (A * B).trace / A.trace), ?_, ?_, ?_⟩
    · exact Matrix.posDef_diagonal_iff.mpr (fun i => div_pos hABpos htr)
    · ext i j
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    · have h1 : (A * Matrix.diagonal (fun _ : n => (A * B).trace / A.trace)).trace
          = A.trace * ((A * B).trace / A.trace) := by
        simp [Matrix.trace, Matrix.mul_diagonal, Finset.sum_mul]
      rw [h1]
      field_simp
