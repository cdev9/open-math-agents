import OMAStatements.S_mo_326335
import Mathlib

open OMA.S_mo_326335 in
theorem OMA.solution : type_of% @OMA.S_mo_326335.main := by
  intro J z τ hτ
  have hsum : ∀ w : ℂ, Summable (fun n : ℤ => jacobiTheta₂_term n w τ) :=
    fun w => (summable_jacobiTheta₂_term_iff w τ).mpr hτ
  have p1 : ∀ w : ℂ, truncated J w τ = truncated 0 w τ + correction J w τ := by
    intro w
    have hsumJ : Summable (fun n : ℕ => jacobiTheta₂_term ((n : ℤ) - J) w τ) :=
      (hsum w).comp_injective (i := fun n : ℕ => (n : ℤ) - J)
        (fun a b h => by simpa using h)
    have h : (∑ i ∈ Finset.range J, jacobiTheta₂_term ((i : ℤ) - J) w τ) +
        ∑' i : ℕ, jacobiTheta₂_term (((i + J : ℕ) : ℤ) - J) w τ =
        ∑' i : ℕ, jacobiTheta₂_term ((i : ℤ) - J) w τ := hsumJ.sum_add_tsum_nat_add J
    have e1 : (fun i : ℕ => jacobiTheta₂_term (((i + J : ℕ) : ℤ) - J) w τ) =
        fun i : ℕ => jacobiTheta₂_term ((i : ℤ) - (0 : ℕ)) w τ := by
      funext i
      congr 1
      push_cast
      try ring
    unfold truncated correction
    rw [← h, e1, add_comm]
  refine ⟨p1 z, ?_⟩
  have t0 : ∀ w : ℂ, truncated 0 w τ = ∑' n : ℕ, jacobiTheta₂_term (n : ℤ) w τ := by
    intro w
    unfold truncated
    congr 1
  have tneg : ∀ n : ℤ, jacobiTheta₂_term n (-z) τ = jacobiTheta₂_term (-n) z τ := by
    intro n
    unfold jacobiTheta₂_term
    congr 1
    push_cast
    try ring
  have hnat : Summable (fun n : ℕ => jacobiTheta₂_term (n : ℤ) z τ) :=
    (hsum z).comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective
  have hneg : Summable (fun n : ℕ => jacobiTheta₂_term (-(n : ℤ)) z τ) :=
    (hsum z).comp_injective (i := fun n : ℕ => -(n : ℤ)) (fun a b h => by simpa using h)
  have hθ : jacobiTheta₂ z τ = ∑' n : ℕ, jacobiTheta₂_term (n : ℤ) z τ +
      ∑' n : ℕ, jacobiTheta₂_term (-(n : ℤ)) z τ - jacobiTheta₂_term 0 z τ := by
    unfold jacobiTheta₂
    exact Summable.tsum_of_nat_of_neg (f := fun n : ℤ => jacobiTheta₂_term n z τ) hnat hneg
  have h00 : jacobiTheta₂_term 0 z τ = 1 := by
    simp [jacobiTheta₂_term]
  have hfun : (fun n : ℕ => jacobiTheta₂_term (n : ℤ) (-z) τ) =
      fun n : ℕ => jacobiTheta₂_term (-(n : ℤ)) z τ := funext (fun n => tneg n)
  rw [p1 z, p1 (-z), hθ, t0 z, t0 (-z), h00, hfun]
  ring
