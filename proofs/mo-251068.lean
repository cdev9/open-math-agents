import OMAStatements.S_mo_251068
import Mathlib

namespace OMA.Aux251068

open OMA.S_mo_251068

lemma prod_mono {ι : Type} (s : Finset ι) (a : ι → (Fin 2 →₀ ℕ)) (b : ι → Polynomial ℚ) :
    ∏ i ∈ s, MvPolynomial.monomial (a i) (b i)
      = MvPolynomial.monomial (∑ i ∈ s, a i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, ih,
      MvPolynomial.monomial_mul]

lemma deg_iff (n d : ℕ) (m : Fin (d + 1) → Fin (n + 1)) :
    (∑ j : Fin (d + 1), degree (m j : ℕ) ((j : ℕ) * (m j : ℕ)) = degree n d) ↔
      ((∑ j : Fin (d + 1), (m j : ℕ)) = n ∧ (∑ j : Fin (d + 1), (j : ℕ) * (m j : ℕ)) = d) := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp [degree, Finsupp.finset_sum_apply] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [degree, Finsupp.finset_sum_apply, h0, h1]

end OMA.Aux251068

open OMA.S_mo_251068 OMA.Aux251068 in
theorem OMA.solution : type_of% @OMA.S_mo_251068.main := by
  intro n d
  classical
  unfold factor
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [prod_mono]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact deg_iff n d m
  · intro m _
    rfl
