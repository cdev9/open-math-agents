import OMAStatements.S_mo_370427
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370427.main := by
  intro f
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    have h := Polynomial.divX_mul_X_add f
    have h2 : f.eval x = (f.divX).eval x * x + f.coeff 0 := by
      conv_lhs => rw [← h]
      simp
    rw [hx] at h2
    exact ⟨-(f.divX).eval x, by linarith⟩
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩
