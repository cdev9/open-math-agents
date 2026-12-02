import OMAStatements.S_mo_48705
import Mathlib

namespace OMA.Aux48705

open Polynomial IntermediateField

theorem irr_six {K : Type} [Field K] {a : K} (h3 : ∀ b : K, b ^ 3 ≠ a) (h2 : ∀ b : K, b ^ 2 ≠ a) :
    Irreducible (X ^ (2 * 3) - C a) := by
  apply X_pow_mul_sub_C_irreducible (X_pow_sub_C_irreducible_of_prime Nat.prime_three h3)
  intro E _ _ x hx
  have hint : IsIntegral K x := not_not.mp fun h => by
    simpa only [degree_zero, degree_X_pow_sub_C (show 0 < 3 by norm_num),
      WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dif_neg h))
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b hb
  apply h2 (Algebra.norm _ b)
  rw [← map_pow, hb, ← adjoin.powerBasis_gen hint,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  simp [minpoly_gen, hx, (show Odd 3 by decide).neg_pow]

lemma two_eq : (2 : ZMod 7) = -5 := by decide

lemma nc3 : ∀ b : ZMod 7, b ^ 3 ≠ 5 := by decide

lemma nc2 : ∀ b : ZMod 7, b ^ 2 ≠ 5 := by decide

end OMA.Aux48705

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by
  intro h
  apply h 0 2
  have e : (X ^ 6 + C (0 : ZMod 7) * X + C (2 : ZMod 7) : (ZMod 7)[X])
      = X ^ (2 * 3) - C (5 : ZMod 7) := by
    rw [OMA.Aux48705.two_eq, map_neg, map_zero, zero_mul, add_zero, sub_eq_add_neg]
  rw [e]
  have hp : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact @OMA.Aux48705.irr_six (ZMod 7) _ 5 OMA.Aux48705.nc3 OMA.Aux48705.nc2
