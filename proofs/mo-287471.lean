import OMAStatements.S_mo_287471
import Mathlib

open Polynomial ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_287471.main := by
  intro n hn
  refine ⟨1, fun _ => 1 + X ^ 2, ?_, ?_, ?_⟩
  · intro t
    rw [Matrix.map_one _ (by simp) (by simp)]
    exact Matrix.PosDef.one
  · intro t
    rw [Matrix.diagonal_map (by simp)]
    rw [Matrix.posDef_diagonal_iff]
    intro i
    have e : Polynomial.eval (t : ℂ) (1 + X ^ 2 : ℂ[X]) = ((1 + t ^ 2 : ℝ) : ℂ) := by
      simp
    rw [e]
    exact Complex.zero_lt_real.mpr (by positivity)
  · rintro ⟨U, hU⟩
    have h := congrArg Matrix.det hU
    rw [Matrix.det_one, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at h
    have h2 := congrArg (Polynomial.eval Complex.I) h
    have h3 : Polynomial.eval Complex.I ((1 + X ^ 2 : ℂ[X]) ^ n) = 0 := by
      simp [Complex.I_sq, zero_pow (Nat.pos_iff_ne_zero.mp hn)]
    rw [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_mul, h3] at h2
    simp at h2
