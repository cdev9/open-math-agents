import OMAStatements.S_mo_507046
import Mathlib

namespace OMA.Aux507046

open scoped ContDiff

lemma quad (A B C : ℝ) : iteratedDeriv 2 (fun t : ℝ => A * t ^ 2 + B * t + C) 0 = 2 * A := by
  have h1 : deriv (fun t : ℝ => A * t ^ 2 + B * t + C) = fun t => 2 * A * t + B := by
    funext t
    have h : HasDerivAt (fun t : ℝ => A * t ^ 2 + B * t + C) (A * (2 * t) + B * 1) t := by
      have := (((hasDerivAt_pow 2 t).const_mul A).add ((hasDerivAt_id t).const_mul B)).add_const C
      simpa using this
    rw [h.deriv]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have h : HasDerivAt (fun t : ℝ => 2 * A * t + B) (2 * A * 1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (2 * A)).add_const B
  rw [h.deriv]; ring

lemma sumupd {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    ∑ j, (Function.update x i y j) ^ 2 = y ^ 2 - x i ^ 2 + ∑ j, x j ^ 2 := by
  have h : ∑ j, ((Function.update x i y j) ^ 2 - x j ^ 2) = y ^ 2 - x i ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  rw [Finset.sum_sub_distrib] at h
  linarith

lemma op {n : ℕ} (c A E : ℝ) (x : Fin n → ℝ) :
    OMA.S_mo_507046.ellipticOp c (fun y : Fin n → ℝ => A * ∑ j, y j ^ 2 + E) x
      = -c * ((n : ℝ) * (2 * A)) := by
  unfold OMA.S_mo_507046.ellipticOp
  have h : ∀ i : Fin n, iteratedDeriv 2 (fun t : ℝ =>
      (fun y : Fin n → ℝ => A * ∑ j, y j ^ 2 + E) (Function.update x i (x i + t))) 0 = 2 * A := by
    intro i
    have e : (fun t : ℝ =>
        (fun y : Fin n → ℝ => A * ∑ j, y j ^ 2 + E) (Function.update x i (x i + t)))
        = fun t : ℝ => A * t ^ 2 + (2 * A * x i) * t + (A * ∑ j, x j ^ 2 + E) := by
      funext t
      simp only [sumupd]
      ring
    rw [e, quad]
  rw [Finset.sum_congr rfl (fun i _ => h i)]
  simp [Finset.sum_const]

end OMA.Aux507046

theorem OMA.solution : type_of% @OMA.S_mo_507046.main := by
  intro n hn a b ha hab
  refine ⟨fun y => b * ∑ j, y j ^ 2 + 0, fun y => a * ∑ j, y j ^ 2 + (b - a), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intro x _
    have h : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    constructor
    · have := mul_nonneg (ha.le.trans hab.le) h
      linarith
    · have := mul_nonneg ha.le h
      linarith
  · intro x hx
    unfold OMA.S_mo_507046.radiusSq at hx
    simp only [hx]
    linarith
  · intro x _
    rw [OMA.Aux507046.op, OMA.Aux507046.op]
    apply le_of_eq
    ring
  · refine ⟨0, ?_, ?_⟩
    · simp [OMA.S_mo_507046.radiusSq]
    · have hn' : n ≠ 0 := by omega
      simp [hn']
      linarith
