import OMAStatements.S_mo_405292
import Mathlib

namespace OMA.Aux405292

open MvPolynomial

lemma exists_equiv (R : Type) [CommRing R] (k : ℕ) :
    ∃ e : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R,
      e (X 0) = X 0 + X 1 ^ k := by
  have h1 : (aeval ![X 0 + X 1 ^ k, X 1] : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R).comp
      (aeval ![X 0 - X 1 ^ k, X 1]) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  have h2 : (aeval ![X 0 - X 1 ^ k, X 1] : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R).comp
      (aeval ![X 0 + X 1 ^ k, X 1]) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  refine ⟨AlgEquiv.ofAlgHom _ _ h1 h2, ?_⟩
  show (aeval ![X 0 + X 1 ^ k, X 1] : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R) (X 0) =
    X 0 + X 1 ^ k
  simp

end OMA.Aux405292

open OMA.Aux405292 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_405292.main := by
  intro p _
  apply Infinite.of_injective (fun k : ℕ => (exists_equiv (ZMod p) k).choose)
  intro k l hkl
  have hk := (exists_equiv (ZMod p) k).choose_spec
  have hl := (exists_equiv (ZMod p) l).choose_spec
  have hkl' : (exists_equiv (ZMod p) k).choose = (exists_equiv (ZMod p) l).choose := hkl
  rw [hkl'] at hk
  have h1 : (X 0 + X 1 ^ k : MvPolynomial (Fin 2) (ZMod p)) = X 0 + X 1 ^ l := hk.symm.trans hl
  have h2 := congrArg MvPolynomial.totalDegree (add_left_cancel h1)
  rw [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow] at h2
  exact h2
