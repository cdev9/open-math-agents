import OMAStatements.S_mo_234993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234993.main := by
  intro M _
  have part1 : ∀ (N : Type) [MonoidWithZero N] [IsCancelMulZero N] [Nontrivial N] (f : M →*₀ N),
      OMA.S_mo_234993.PrimeIdeal {x | f x = 0} := by
    intro N _ _ _ f
    refine ⟨by simp, by simp, ?_⟩
    intro x y
    simp only [Set.mem_setOf_eq, map_mul]
    exact mul_eq_zero
  refine ⟨part1, ?_, ?_⟩
  · intro P
    constructor
    · rintro ⟨h0, h1, hmul⟩
      classical
      refine ⟨{ toFun := fun x => if x ∈ P then 0 else 1
                map_zero' := by simp [h0]
                map_one' := by simp [h1]
                map_mul' := ?_ }, ?_⟩
      · intro x y
        by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp [hmul, hx, hy]
      · intro x
        by_cases hx : x ∈ P <;> simp [hx]
    · rintro ⟨χ, hχ⟩
      have h := part1 (ZMod 2) χ
      have hset : {x | χ x = 0} = P := by
        ext x; exact hχ x
      rw [hset] at h
      exact h
  · refine ⟨{p | p.1 = 0}, ⟨by simp, by simp, ?_⟩, (1, 0), (1, 0), (1, 1), by simp, by simp,
      by simp, by decide, by decide⟩
    intro x y
    simp only [Set.mem_setOf_eq, Prod.fst_mul]
    exact mul_eq_zero
