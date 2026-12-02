import OMAStatements.S_mo_363373
import Mathlib

namespace OMA.Aux363373

open Polynomial

lemma order5 (A : Matrix (Fin 3) (Fin 3) ℚ) (h5 : A ^ 5 = 1) : A = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hirr : Irreducible (cyclotomic 5 ℚ) := cyclotomic.irreducible_rat (by norm_num)
  have hdeg : (cyclotomic 5 ℚ).natDegree = 4 := by
    rw [natDegree_cyclotomic, Nat.totient_prime (by norm_num)]
  have hndvd : ¬ cyclotomic 5 ℚ ∣ A.charpoly := by
    intro hd
    have h1 := natDegree_le_of_dvd hd (Matrix.charpoly_monic A).ne_zero
    rw [hdeg, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h1
    omega
  obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).mpr hndvd
  have h2 := congrArg (aeval A) hab
  rw [map_add, map_mul, map_mul, Matrix.aeval_self_charpoly, mul_zero, add_zero, map_one] at h2
  have h3 := congrArg (aeval A) (cyclotomic_prime_mul_X_sub_one ℚ 5)
  rw [map_mul, map_sub, map_sub, map_pow, aeval_X, map_one, h5, sub_self] at h3
  have h4 : aeval A a * (aeval A (cyclotomic 5 ℚ) * (A - 1)) = 0 := by
    rw [h3, mul_zero]
  rw [← mul_assoc, h2, one_mul] at h4
  exact sub_eq_zero.mp h4

end OMA.Aux363373

theorem OMA.solution : type_of% @OMA.S_mo_363373.main := by
  rintro ⟨f, hf⟩
  have hmem : finRotate 5 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  have hc5 : (⟨finRotate 5, hmem⟩ : alternatingGroup (Fin 5)) ^ 5 = 1 := by
    apply Subtype.ext
    show (finRotate 5) ^ 5 = 1
    decide
  have hc1 : (⟨finRotate 5, hmem⟩ : alternatingGroup (Fin 5)) ≠ 1 := by
    intro h
    have h1 := congrArg Subtype.val h
    have h2 : finRotate 5 ≠ 1 := by decide
    exact h2 h1
  have hM5 : (f ⟨finRotate 5, hmem⟩) ^ 5 = 1 := by
    rw [← map_pow, hc5, map_one]
  have hM1 : f ⟨finRotate 5, hmem⟩ ≠ 1 := by
    intro h
    apply hc1
    apply hf
    rw [h, map_one]
  have hA5 : ((Int.castRingHom ℚ).mapMatrix
      ((f ⟨finRotate 5, hmem⟩ : Matrix.GeneralLinearGroup (Fin 3) ℤ) :
        Matrix (Fin 3) (Fin 3) ℤ)) ^ 5 = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hM5, Units.val_one, map_one]
  have hA1 := OMA.Aux363373.order5 _ hA5
  apply hM1
  apply Units.ext
  have hinj : Function.Injective ((Int.castRingHom ℚ).mapMatrix :
      Matrix (Fin 3) (Fin 3) ℤ → Matrix (Fin 3) (Fin 3) ℚ) := by
    intro x y hxy
    ext i j
    have h1 := congrFun (congrFun hxy i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] at h1
    exact_mod_cast h1
  apply hinj
  rw [hA1, Units.val_one, map_one]
