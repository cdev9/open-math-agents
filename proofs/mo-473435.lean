import OMAStatements.S_mo_473435
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun a b => b ≤ a, fun n => {k | k ≤ n}, ?_, ?_, ?_⟩
  · intro n k hk
    have hk' : k ≤ n := hk
    show k ≤ n + 1
    omega
  · intro n
    refine ⟨n, (le_refl n : n ≤ n), ?_⟩
    intro y hy
    exact ⟨n, (le_refl n : n ≤ n), le_refl n, hy⟩
  · rintro ⟨x, _, hx⟩
    obtain ⟨z, _, hz1, hz2⟩ := hx (x + 1) (Set.mem_iUnion.mpr ⟨x + 1, (le_refl (x + 1) : x + 1 ≤ x + 1)⟩)
    have h1 : z ≤ x := hz1
    have h2 : x + 1 ≤ z := hz2
    omega
