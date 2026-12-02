import OMAStatements.S_mo_460930
import Mathlib

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460930.main) := by
  rintro ⟨G, ⟨e⟩⟩
  have x : G.obj PEmpty := e.inv.app PEmpty (0 : Multiset PEmpty)
  exact (G.ε.app PEmpty x).elim
