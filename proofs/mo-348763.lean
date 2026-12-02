import OMAStatements.S_mo_348763
import Mathlib

open CategoryTheory Opposite

namespace OMA.Aux348763

abbrev S := SingleObj ℤˣ

abbrev st : S := SingleObj.star ℤˣ

def Z : (S × S)ᵒᵖ ⥤ Type where
  obj _ := ℤˣ
  map φ := TypeCat.ofHom (fun z : ℤˣ => (show ℤˣ from φ.unop.1) * (show ℤˣ from φ.unop.2) * z)
  map_id X := by
    ext z
    show (((1 : ℤˣ) * (1 : ℤˣ) * z : ℤˣ) : ℤ) = (z : ℤ)
    simp
  map_comp φ ψ := by
    ext z
    show ((((show ℤˣ from φ.unop.1) * (show ℤˣ from ψ.unop.1)) *
        ((show ℤˣ from φ.unop.2) * (show ℤˣ from ψ.unop.2)) * z : ℤˣ) : ℤ) =
      ((((show ℤˣ from ψ.unop.1) * (show ℤˣ from ψ.unop.2)) *
        (((show ℤˣ from φ.unop.1) * (show ℤˣ from φ.unop.2)) * z) : ℤˣ) : ℤ)
    simp only [Units.val_mul]
    ring

lemma Zmap (f g : ℤˣ) (z : Z.obj (op (st, st))) :
    Z.map (Quiver.Hom.op (show (st, st) ⟶ (st, st) from (f, g))) z =
      (show Z.obj (op (st, st)) from f * g * (show ℤˣ from z)) := rfl

end OMA.Aux348763

open OMA.Aux348763 OMA.S_mo_348763 in
theorem OMA.solution : type_of% @OMA.S_mo_348763.main := by
  refine ⟨S, S, inferInstance, inferInstance, Z, ?_⟩
  rintro X Y ⟨e, hinj, hnat⟩
  have h1 := hnat (a := st) (a' := st) (b := st) (b' := st)
    (show ℤˣ from -1) (show ℤˣ from -1) (show Z.obj (op (st, st)) from (1 : ℤˣ))
  have h2 := hnat (a := st) (a' := st) (b := st) (b' := st)
    (show ℤˣ from -1) (show ℤˣ from 1) (show Z.obj (op (st, st)) from (1 : ℤˣ))
  rw [Zmap] at h1 h2
  rw [show ((-1 : ℤˣ) * (-1) * 1) = 1 by decide] at h1
  rw [show ((-1 : ℤˣ) * 1 * 1) = -1 by decide] at h2
  have h1a := congrArg Prod.fst h1
  have h2a := congrArg Prod.fst h2
  have h2b := congrArg Prod.snd h2
  have hY : Y.map (Quiver.Hom.op (show st ⟶ st from (show ℤˣ from 1))) = 𝟙 _ := Y.map_id _
  have key : e st st (show Z.obj (op (st, st)) from (-1 : ℤˣ)) =
      e st st (show Z.obj (op (st, st)) from (1 : ℤˣ)) := by
    apply Prod.ext
    · exact h2a.trans h1a.symm
    · have hY2 : (Y.map (Quiver.Hom.op (show st ⟶ st from (show ℤˣ from 1))))
          (e st st (show Z.obj (op (st, st)) from (1 : ℤˣ))).2 =
          (e st st (show Z.obj (op (st, st)) from (1 : ℤˣ))).2 := by
        rw [hY]
        rfl
      exact h2b.trans hY2
  have hcontra : (-1 : ℤˣ) = 1 := hinj _ _ key
  exact absurd hcontra (by decide)
