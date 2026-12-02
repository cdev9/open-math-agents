import OMAStatements.S_arxiv_1910_11723
import Mathlib

namespace OMA.Aux191011723

open MvPolynomial OMA.S_arxiv_1910_11723

variable {m : ℕ}

lemma pderiv_uSum (α : Fin m) (B : Finset (Fin m)) :
    pderiv α (uSum B) = C (delta α B) := by
  unfold uSum delta
  rw [map_sum]
  simp only [pderiv_X, Pi.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs <;> simp

lemma pderiv_comm (α i : Fin m) (f : MvPolynomial (Fin m) ℝ) :
    pderiv α (pderiv i f) = pderiv i (pderiv α f) := by
  have h : ⁅(pderiv α : Derivation ℝ (MvPolynomial (Fin m) ℝ) (MvPolynomial (Fin m) ℝ)),
      (pderiv i : Derivation ℝ (MvPolynomial (Fin m) ℝ) (MvPolynomial (Fin m) ℝ))⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro j
    rw [Derivation.commutator_apply, pderiv_X, pderiv_X]
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have h2 : pderiv α (pderiv i f) - pderiv i (pderiv α f) = 0 := by
    rw [← Derivation.commutator_apply, h]
    rfl
  exact sub_eq_zero.mp h2

lemma pderiv_Eop (α : Fin m) (k : ℝ) (f : MvPolynomial (Fin m) ℝ) :
    pderiv α (Eop k f) = pderiv α f + Eop k (pderiv α f) := by
  unfold Eop
  rw [map_sub, map_sum, pderiv_C_mul]
  have h1 : ∀ i, pderiv α (X i * pderiv i f) =
      (if i = α then pderiv i f else 0) + X i * pderiv i (pderiv α f) := by
    intro i
    rw [pderiv_mul, pderiv_X, Pi.single_apply, pderiv_comm]
    split_ifs <;> ring
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

end OMA.Aux191011723

open MvPolynomial OMA.S_arxiv_1910_11723 OMA.Aux191011723 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11723.main := by
  intro n k A B α f
  constructor
  · rw [pderiv_mul, pderiv_uSum, pderiv_Eop]
    ring
  · rw [pderiv_mul, pderiv_uSum]
    ring
