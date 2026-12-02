import OMAStatements.S_mo_234862
import Mathlib

namespace OMA.Aux234862
universe u

def toG {V : Type u} (R : V → V → Prop) : SimpleGraph (V ⊕ V) where
  Adj a b := Sum.elim (fun i => Sum.elim (fun _ => False) (fun j => R i j) b)
    (fun j => Sum.elim (fun i => R i j) (fun _ => False) b) a
  symm := ⟨by rintro (a | a) (b | b) h <;> simp_all⟩
  loopless := ⟨by rintro (a | a) h <;> simp_all⟩

end OMA.Aux234862

open OMA.Aux234862 in
theorem OMA.solution : type_of% @OMA.S_mo_234862.main := by
  intro V
  refine ⟨{ toFun := fun G i j => G.val.Adj (.inl i) (.inr j)
            invFun := fun R => Subtype.mk (toG R)
              ⟨by intro i j; simp [toG], by intro i j; simp [toG]⟩
            left_inv := ?_
            right_inv := ?_ }, fun G i j => Iff.rfl⟩
  · rintro ⟨G, h1, h2⟩
    apply Subtype.ext
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [toG, h1, h2, SimpleGraph.adj_comm]
  · intro R
    funext i j
    simp [toG]
