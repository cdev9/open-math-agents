import OMAStatements.S_mo_87099
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_87099.main := by
  intro d n A B
  have h1 : (A * Bᵀ) * (A * Bᵀ)ᵀ = A * Bᵀ * B * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have h2 : Polynomial.X ^ n * ((A * Bᵀ) * (A * Bᵀ)ᵀ).charpoly =
      Polynomial.X ^ d * (Aᵀ * A * (Bᵀ * B)).charpoly := by
    rw [h1]
    have e := Matrix.charpoly_mul_comm' A (Bᵀ * B * Aᵀ)
    simp only [Fintype.card_fin] at e
    have e2 : A * (Bᵀ * B * Aᵀ) = A * Bᵀ * B * Aᵀ := by simp only [Matrix.mul_assoc]
    have e3 : (Bᵀ * B * Aᵀ * A).charpoly = (Aᵀ * A * (Bᵀ * B)).charpoly := by
      rw [Matrix.mul_assoc (Bᵀ * B) Aᵀ A]
      exact Matrix.charpoly_mul_comm _ _
    rw [e2, e3] at e
    exact e
  refine ⟨h1, h2, ?_⟩
  intro μ hμ
  have h3 := congrArg (Polynomial.eval μ) h2
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h3
  simp only [Polynomial.IsRoot.def]
  constructor
  · intro h
    rw [h, mul_zero] at h3
    exact (mul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero _ hμ)
  · intro h
    rw [h, mul_zero] at h3
    exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero _ hμ)
