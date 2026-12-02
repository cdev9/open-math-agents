import OMAStatements.S_mo_181767
import Mathlib

namespace OMA.Aux181767

open OMA.S_mo_181767

set_option maxRecDepth 100000 in
lemma hcard : Fintype.card (Fin 4 → ZMod 2) = 16 := by decide

set_option maxRecDepth 100000 in
lemma hreg : ∀ v : Fin 4 → ZMod 2, cayley.degree v = 5 := by decide

set_option maxRecDepth 100000 in
lemma hadj : ∀ v w : Fin 4 → ZMod 2, cayley.Adj v w →
    Fintype.card (cayley.commonNeighbors v w) = 0 := by decide

set_option maxRecDepth 100000 in
lemma hnadj : ∀ v w : Fin 4 → ZMod 2, v ≠ w → ¬ cayley.Adj v w →
    Fintype.card (cayley.commonNeighbors v w) = 2 := by decide

end OMA.Aux181767

theorem OMA.solution : type_of% @OMA.S_mo_181767.main :=
  { card := OMA.Aux181767.hcard
    regular := OMA.Aux181767.hreg
    of_adj := OMA.Aux181767.hadj
    of_not_adj := OMA.Aux181767.hnadj }
