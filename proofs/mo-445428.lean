import OMAStatements.S_mo_445428
import Mathlib

namespace OMA.Aux445428

lemma A (t : ℂ) (ht : t ≠ 0) :
    (Real.pi : ℂ) ^ (t / 2) / Complex.Gamma (t / 2 + 1) * (-t) = -2 * (Complex.Gammaℝ t)⁻¹ := by
  have h2 : t / 2 ≠ 0 := div_ne_zero ht two_ne_zero
  rw [Complex.Gammaℝ_def, Complex.Gamma_add_one _ h2]
  have h3 : (Real.pi : ℂ) ^ (-t / 2) = ((Real.pi : ℂ) ^ (t / 2))⁻¹ := by
    rw [show -t / 2 = -(t / 2) by ring, Complex.cpow_neg]
  rw [h3, mul_inv, inv_inv, div_eq_mul_inv, mul_inv]
  generalize (Complex.Gamma (t / 2))⁻¹ = Gi
  generalize (Real.pi : ℂ) ^ (t / 2) = a
  field_simp

end OMA.Aux445428

theorem OMA.solution : type_of% @OMA.S_mo_445428.main := by
  intro s hs0 hs1
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  unfold OMA.S_mo_445428.V OMA.S_mo_445428.Bplus
  have e1 : (Real.pi : ℂ) ^ (s / 2) / Complex.Gamma (s / 2 + 1) * (-s * riemannZeta (1 - s))
      = ((Real.pi : ℂ) ^ (s / 2) / Complex.Gamma (s / 2 + 1) * (-s)) * riemannZeta (1 - s) := by
    ring
  have e2 : (Real.pi : ℂ) ^ ((1 - s) / 2) / Complex.Gamma ((1 - s) / 2 + 1)
        * (-(1 - s) * riemannZeta (1 - (1 - s)))
      = ((Real.pi : ℂ) ^ ((1 - s) / 2) / Complex.Gamma ((1 - s) / 2 + 1) * (-(1 - s)))
        * riemannZeta s := by
    rw [sub_sub_cancel]
    ring
  rw [e1, e2, OMA.Aux445428.A s hs0, OMA.Aux445428.A (1 - s) h1s,
    riemannZeta_def_of_ne_zero hs0, riemannZeta_def_of_ne_zero h1s,
    completedRiemannZeta_one_sub]
  ring
