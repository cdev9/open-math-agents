import OMAStatements.S_mo_38952
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_38952.main := by
  refine ⟨(1, 0), by simp, ?_, ?_⟩
  · intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    refine ⟨Submodule.span (ZMod p) {((1 : ZMod p), (0 : ZMod p))}, ?_, ?_⟩
    · exact finrank_span_singleton (by simp)
    · have h := Submodule.mem_span_singleton_self (R := ZMod p) ((1 : ZMod p), (0 : ZMod p))
      simpa using h
  · have h0 : Tendsto (fun i : ℕ => ((Nat.nth Nat.Prime i : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
    have h1 : Tendsto (fun i : ℕ => ((Nat.nth Nat.Prime i : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 h0)
    exact h1.cesaro
