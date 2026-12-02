import OMAStatements.S_mo_366081
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_366081.main := by
  intro m n hnm
  have hdeg : (OMA.S_mo_366081.legendre n).natDegree ≤ n := by
    unfold OMA.S_mo_366081.legendre
    have h1 : ((shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree ≤ n := by
      have h := natDegree_map_le (f := Int.castRingHom ℝ) (p := shiftedLegendre n)
      rw [natDegree_shiftedLegendre] at h
      exact h
    have h2 : ((1 - X) * C (1 / 2 : ℝ)).natDegree ≤ 1 := by
      refine (natDegree_mul_C_le _ _).trans ?_
      refine (natDegree_sub_le _ _).trans ?_
      simp
    calc _ ≤ ((shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree
          * ((1 - X) * C (1 / 2 : ℝ)).natDegree := natDegree_comp_le
      _ ≤ n * 1 := Nat.mul_le_mul h1 h2
      _ = n := mul_one n
  have hz : (derivative^[m]) (OMA.S_mo_366081.legendre n) = 0 :=
    iterate_derivative_eq_zero (lt_of_le_of_lt hdeg hnm)
  have hf : ∀ θ : ℝ, OMA.S_mo_366081.ferrers m n (Real.cos θ) = 0 := by
    intro θ
    unfold OMA.S_mo_366081.ferrers
    rw [hz]
    simp
  simp [hf]
