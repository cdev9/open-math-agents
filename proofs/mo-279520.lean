import OMAStatements.S_mo_279520
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  unfold OMA.S_mo_279520.P₁ OMA.S_mo_279520.P₂ OMA.S_mo_279520.P₃ OMA.S_mo_279520.P₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
      derivative_ofNat, map_natCast]
    push_cast
    ring
  · simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
      derivative_ofNat, map_natCast]
    push_cast
    ring
  · simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
      derivative_ofNat, map_natCast]
    push_cast
    ring
  · intro h
    have h' := congrArg (Polynomial.eval 0) h
    simp [derivative_X_pow] at h'
