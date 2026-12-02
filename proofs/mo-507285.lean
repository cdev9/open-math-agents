import OMAStatements.S_mo_507285
import Mathlib

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_507285.main := by
  intro C _ _
  refine ⟨preadditiveYoneda, inferInstance, inferInstance, fun X => inferInstance, ?_⟩
  intro X F G _ _ e he h
  obtain ⟨x, hx⟩ := he (op X) ((ConcreteCategory.hom (h.app (op X))) (𝟙 X))
  let g : preadditiveYoneda.obj X ⟶ F :=
    { app := fun Y => AddCommGrpCat.ofHom
        { toFun := fun (f : Y.unop ⟶ X) => (ConcreteCategory.hom (F.map f.op)) x
          map_zero' := by
            show (ConcreteCategory.hom (F.map (0 : op X ⟶ Y))) x = 0
            rw [Functor.map_zero]
            rfl
          map_add' := by
            intro f f'
            show (ConcreteCategory.hom (F.map ((f : Y.unop ⟶ X).op + (f' : Y.unop ⟶ X).op))) x = _
            rw [Functor.map_add]
            rfl }
      naturality := by
        intro Y Y' φ
        ext f
        show (ConcreteCategory.hom (F.map ((f : Y.unop ⟶ X).op ≫ φ))) x =
          (ConcreteCategory.hom (F.map φ)) ((ConcreteCategory.hom (F.map (f : Y.unop ⟶ X).op)) x)
        rw [F.map_comp]
        rfl }
  refine ⟨g, ?_⟩
  ext Y f
  have n1 := congrArg (fun m => (ConcreteCategory.hom m) x) (e.naturality (f : Y.unop ⟶ X).op)
  have n2 := congrArg (fun m => (ConcreteCategory.hom m) (𝟙 X))
    (h.naturality (f : Y.unop ⟶ X).op)
  have n1' : (ConcreteCategory.hom (e.app Y)) ((ConcreteCategory.hom (F.map (f : Y.unop ⟶ X).op)) x)
      = (ConcreteCategory.hom (G.map (f : Y.unop ⟶ X).op)) ((ConcreteCategory.hom (e.app (op X))) x) :=
    n1
  have n2' : (ConcreteCategory.hom (h.app Y)) ((f : Y.unop ⟶ X) ≫ 𝟙 X)
      = (ConcreteCategory.hom (G.map (f : Y.unop ⟶ X).op))
        ((ConcreteCategory.hom (h.app (op X))) (𝟙 X)) := n2
  show (ConcreteCategory.hom (e.app Y)) ((ConcreteCategory.hom (F.map (f : Y.unop ⟶ X).op)) x) =
    (ConcreteCategory.hom (h.app Y)) f
  rw [n1', hx, ← n2']
  exact congrArg (ConcreteCategory.hom (h.app Y)) (Category.comp_id (f : Y.unop ⟶ X))
