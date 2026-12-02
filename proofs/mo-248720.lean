import OMAStatements.S_mo_248720
import Mathlib

open scoped Manifold ContDiff in
open MulAction in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248720.main) := by
  intro h
  letI cs : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty := ChartedSpace.empty _ _
  letI act : MulAction Circle Empty :=
    { smul := fun _ x => x
      one_smul := fun x => x.elim
      mul_smul := fun _ _ x => x.elim }
  haveI hs : ContMDiffSMul (𝓡 1) (𝓡 0) ∞ Circle Empty := ⟨fun x => x.2.elim⟩
  haveI he : IsEmpty (orbitRel.Quotient Circle Empty) :=
    ⟨fun x => Quotient.inductionOn' x (fun e => e.elim)⟩
  have h1 := h 1 0 0 Circle Empty (fun γ x => x.elim) inferInstance inferInstance
    (ChartedSpace.empty _ _)
  omega
