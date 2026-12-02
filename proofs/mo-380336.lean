import OMAStatements.S_mo_380336
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ => 0) (fun _ => 1)) (by
      intro u v h
      rcases u with u | u <;> rcases v with v | v <;> simp [completeBipartiteGraph] at h ⊢)⟩
  · intro v
    rcases v with v | v <;> fin_cases v <;> first | decide | simp [OMA.S_mo_380336.L]
  · rintro ⟨c, hc, hadj⟩
    have a0 := hc (Sum.inl 0)
    have a1 := hc (Sum.inl 1)
    have a2 := hc (Sum.inl 2)
    have b0 := hc (Sum.inr 0)
    have b1 := hc (Sum.inr 1)
    have b2 := hc (Sum.inr 2)
    simp [OMA.S_mo_380336.L] at a0 a1 a2 b0 b1 b2
    have e : ∀ i j : Fin 3, c (Sum.inl i) ≠ c (Sum.inr j) :=
      fun i j => hadj _ _ (by simp [completeBipartiteGraph])
    have e00 := e 0 0
    have e01 := e 0 1
    have e02 := e 0 2
    have e10 := e 1 0
    have e11 := e 1 1
    have e12 := e 1 2
    have e20 := e 2 0
    have e21 := e 2 1
    have e22 := e 2 2
    omega
