import OMAStatements.S_mo_368023
import Mathlib

namespace OMA.Aux368023

def d0 (a b c : ZMod 2) : ℤˣ := if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1

lemma c1 : ∀ a b c x : ZMod 2,
    d0 b c x * (d0 (a + b) c x)⁻¹ * d0 a (b + c) x * (d0 a b (c + x))⁻¹ * d0 a b c = 1 := by
  decide

lemma c2 : ∀ a b c : ZMod 2,
    d0 a b c * (d0 a c b)⁻¹ * d0 b c a * (d0 b a c)⁻¹ * d0 c a b * (d0 c b a)⁻¹ = 1 := by
  decide

lemma t1 : d0 1 1 1 = -1 := by decide

lemma t2 : d0 1 0 1 = 1 := by decide

end OMA.Aux368023

open OMA.Aux368023 in
theorem OMA.solution : type_of% @OMA.S_mo_368023.main := by
  refine ⟨fun a b c => Units.map (Int.castRingHom ℂ).toMonoidHom (d0 a b c), ?_, ?_, ?_⟩
  · intro a b c x
    have h := congrArg (Units.map (Int.castRingHom ℂ).toMonoidHom) (c1 a b c x)
    simp only [map_mul, map_inv, map_one] at h
    exact h
  · intro a b c
    have h := congrArg (Units.map (Int.castRingHom ℂ).toMonoidHom) (c2 a b c)
    simp only [map_mul, map_inv, map_one] at h
    exact h
  · rintro ⟨e, he⟩
    have h1 : Units.map (Int.castRingHom ℂ).toMonoidHom (d0 1 1 1) =
        e 1 1 * (e ((1 : ZMod 2) + 1) 1)⁻¹ * e 1 ((1 : ZMod 2) + 1) * (e 1 1)⁻¹ := he 1 1 1
    have h2 : Units.map (Int.castRingHom ℂ).toMonoidHom (d0 1 0 1) =
        e 0 1 * (e ((1 : ZMod 2) + 0) 1)⁻¹ * e 1 ((0 : ZMod 2) + 1) * (e 1 0)⁻¹ := he 1 0 1
    rw [show (1 : ZMod 2) + 1 = 0 by decide] at h1
    rw [show (1 : ZMod 2) + 0 = 1 by decide, show (0 : ZMod 2) + 1 = 1 by decide] at h2
    have hd1 : ((Units.map (Int.castRingHom ℂ).toMonoidHom (d0 1 1 1) : ℂˣ) : ℂ) = -1 := by
      rw [t1]
      simp
    have hd2 : ((Units.map (Int.castRingHom ℂ).toMonoidHom (d0 1 0 1) : ℂˣ) : ℂ) = 1 := by
      rw [t2]
      simp
    have hmul : ((Units.map (Int.castRingHom ℂ).toMonoidHom (d0 1 1 1) : ℂˣ) : ℂ) *
        ((Units.map (Int.castRingHom ℂ).toMonoidHom (d0 1 0 1) : ℂˣ) : ℂ) = 1 := by
      rw [h1, h2]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      have a1 := (e 1 1).ne_zero
      have a2 := (e 0 1).ne_zero
      have a3 := (e 1 0).ne_zero
      field_simp
    rw [hd1, hd2] at hmul
    norm_num at hmul
