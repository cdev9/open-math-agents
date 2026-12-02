import OMAStatements.S_mo_190770
import Mathlib

namespace OMA.Aux190770

set_option maxRecDepth 100000 in
lemma sq_one : ∀ g h : Equiv.Perm (Fin 3),
    (g * h * g⁻¹ * h⁻¹) ^ 2 = 1 → g * h * g⁻¹ * h⁻¹ = 1 := by
  decide

set_option maxRecDepth 100000 in
lemma comm_iff : ∀ σ : Equiv.Perm (Fin 3),
    (∃ g h : Equiv.Perm (Fin 3), σ = g * h * g⁻¹ * h⁻¹) ↔ Equiv.Perm.sign σ = 1 := by
  decide

end OMA.Aux190770

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  refine ⟨?_, OMA.Aux190770.comm_iff⟩
  intro g h hord
  have h2 : (g * h * g⁻¹ * h⁻¹) ^ 2 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one _
  have h1 := OMA.Aux190770.sq_one g h h2
  rw [h1, orderOf_one] at hord
  omega
