import OMAStatements.S_mo_254397
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_254397.main := by
  intro d G M _ _ _ _ _ _ _ _ _ n c₁ c₂ h q target
  have nat := HomologicalComplex.homologyπ_naturality q n
  have e : ∀ c, target.homologyπ n (HomologicalComplex.cyclesMap q n c)
      = HomologicalComplex.homologyMap q n
        ((OMA.S_mo_254397.integerChains.obj (TopCat.of M)).homologyπ n c) := by
    intro c
    have h2 := ConcreteCategory.congr_hom nat c
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h2
    exact h2.symm
  rw [e, e, h]
