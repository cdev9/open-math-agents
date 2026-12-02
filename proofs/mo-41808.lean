import OMAStatements.S_mo_41808
import Mathlib

open Matrix Unitary

theorem OMA.solution : type_of% @OMA.S_mo_41808.main := by
  intro n M hM
  intro h U D X S
  have hnn : ∀ i, 0 ≤ h.eigenvalues i := fun i => hM.eigenvalues_nonneg i
  have hDD : D * D = Matrix.diagonal h.eigenvalues := by
    show Matrix.diagonal (Real.sqrt ∘ h.eigenvalues) * Matrix.diagonal (Real.sqrt ∘ h.eigenvalues)
      = Matrix.diagonal h.eigenvalues
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hnn i)
  have hDt : Dᵀ = D := Matrix.diagonal_transpose _
  have hspec : M = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal h.eigenvalues
      * star (U : Matrix (Fin n) (Fin n) ℝ) := by
    have h0 := h.spectral_theorem
    rw [RCLike.ofReal_real_eq_id, Function.id_comp] at h0
    exact h0
  have hstar : star (U : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hX : X = (U : Matrix (Fin n) (Fin n) ℝ) * D := rfl
  have hS : S = (U : Matrix (Fin n) (Fin n) ℝ) * D * star (U : Matrix (Fin n) (Fin n) ℝ) := rfl
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal (fun i => Real.sqrt_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · calc X * Xᵀ = (U : Matrix (Fin n) (Fin n) ℝ) * D
          * (D * star (U : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [hX, Matrix.transpose_mul, hDt, hstar]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * (D * D) * star (U : Matrix (Fin n) (Fin n) ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal h.eigenvalues
          * star (U : Matrix (Fin n) (Fin n) ℝ) := by rw [hDD]
      _ = M := hspec.symm
  · rw [hS, Matrix.star_eq_conjTranspose]
    exact hD.mul_mul_conjTranspose_same _
  · calc S * S = (U : Matrix (Fin n) (Fin n) ℝ) * D
          * (star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ))
          * D * star (U : Matrix (Fin n) (Fin n) ℝ) := by
          rw [hS]
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * (D * D) * star (U : Matrix (Fin n) (Fin n) ℝ) := by
          rw [hUU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal h.eigenvalues
          * star (U : Matrix (Fin n) (Fin n) ℝ) := by rw [hDD]
      _ = M := hspec.symm
