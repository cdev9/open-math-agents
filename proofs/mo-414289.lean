import OMAStatements.S_mo_414289
import Mathlib

namespace OMA.Aux414289
open OMA.S_mo_414289

abbrev G := Multiplicative (ZMod 3)
abbrev B := MonoidAlgebra ℚ G

theorem g_pow (x : G) : x ^ 3 = 1 := by
  revert x; decide

theorem subQ (f g : ℚ →ₐ[ℚ] ℚ) : f = g := by
  apply AlgHom.ext
  intro q
  rw [eq_ratCast f q, eq_ratCast g q]

theorem subB (f g : B →ₐ[ℚ] ℚ) : f = g := by
  apply MonoidAlgebra.algHom_ext
  · intro x
    have key : ∀ h : B →ₐ[ℚ] ℚ, h (MonoidAlgebra.single x 1) = 1 := by
      intro h
      have h3 : h (MonoidAlgebra.single x 1) ^ 3 = 1 ^ 3 := by
        rw [← map_pow, MonoidAlgebra.single_pow, g_pow, one_pow, ← MonoidAlgebra.one_def, map_one]
      exact (Odd.strictMono_pow (by decide : Odd 3)).injective h3
    rw [key f, key g]
  · exact subQ _ _

end OMA.Aux414289

open OMA.S_mo_414289 OMA.Aux414289 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414289.main) := by
  intro h
  have hne : Nonempty (Pts ℚ ≃* Pts B) := by
    refine ⟨{ toFun := fun _ => (Bialgebra.counitAlgHom ℚ B : B →ₐ[ℚ] ℚ)
              invFun := fun _ => (AlgHom.id ℚ ℚ : ℚ →ₐ[ℚ] ℚ)
              left_inv := fun a => subQ _ _
              right_inv := fun a => subB _ _
              map_mul' := fun a b => subB _ _ }⟩
  obtain ⟨e⟩ := h ℚ B hne
  let a : ℚ ≃ₐ[ℚ] B := e
  have h1 : a (a.symm (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) 1)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) 1 := a.apply_symm_apply _
  have h2 : a (a.symm (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) 1)) =
      algebraMap ℚ B (a.symm (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) 1)) :=
    a.commutes _
  rw [h1] at h2
  have h3 := congrArg (fun z : B => z.coeff (Multiplicative.ofAdd (1 : ZMod 3))) h2
  have hg : (1 : G) ≠ Multiplicative.ofAdd (1 : ZMod 3) := by decide
  simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.coeff_single] at h3
