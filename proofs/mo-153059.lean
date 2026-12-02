import OMAStatements.S_mo_153059
import Mathlib

namespace OMA.Aux153059

theorem A (n : ℕ) (f : Fin n → Fin 3) :
    (∑ i, (((f i : ℕ) : ℤ) - 1) * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ)) =
      ((finFunctionFinEquiv f : ℕ) : ℤ) := by
  rw [finFunctionFinEquiv_apply]
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem B (n : ℕ) (c : Fin n → ℤ) (hc : ∀ i, c i ∈ ({-1, 0, 1} : Set ℤ)) :
    ∃ f : Fin n → Fin 3, c = fun i => ((f i : ℕ) : ℤ) - 1 := by
  have h3 : ∀ i, (c i + 1).toNat < 3 := by
    intro i
    have h := hc i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    omega
  refine ⟨fun i => ⟨(c i + 1).toNat, h3 i⟩, ?_⟩
  funext i
  have h := hc i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  show c i = (((c i + 1).toNat : ℕ) : ℤ) - 1
  omega

theorem C (n : ℕ) (f : Fin n → Fin 3) (i : Fin n) :
    ((f i : ℕ) : ℤ) - 1 ∈ ({-1, 0, 1} : Set ℤ) := by
  have h := (f i).2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end OMA.Aux153059

open OMA.Aux153059 in
theorem OMA.solution : type_of% @OMA.S_mo_153059.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨f, rfl⟩ := B n c hc
    show (∑ i, (((f i : ℕ) : ℤ) - 1) * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ)) ∈
      Set.Ico (0 : ℤ) (3 ^ n)
    rw [A]
    constructor
    · exact Int.natCast_nonneg _
    · exact_mod_cast (finFunctionFinEquiv f).2
  · intro c hc c' hc' h
    obtain ⟨f, rfl⟩ := B n c hc
    obtain ⟨f', rfl⟩ := B n c' hc'
    have h' : ((finFunctionFinEquiv f : ℕ) : ℤ) = ((finFunctionFinEquiv f' : ℕ) : ℤ) := by
      rw [← A n f, ← A n f']
      exact h
    have h2 : finFunctionFinEquiv f = finFunctionFinEquiv f' := Fin.ext (by exact_mod_cast h')
    have h3 := finFunctionFinEquiv.injective h2
    rw [h3]
  · intro m hm
    have hlt : m.toNat < 3 ^ n := by
      have h1 := hm.1
      have h2 := hm.2
      zify
      rw [Int.toNat_of_nonneg h1]
      exact h2
    refine ⟨fun i => ((finFunctionFinEquiv.symm ⟨m.toNat, hlt⟩ i : ℕ) : ℤ) - 1,
      fun i => C n _ i, ?_⟩
    show (∑ i, (((finFunctionFinEquiv.symm ⟨m.toNat, hlt⟩ i : ℕ) : ℤ) - 1) * 3 ^ (i : ℕ) +
      ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ)) = m
    rw [A, Equiv.apply_symm_apply]
    exact Int.toNat_of_nonneg hm.1
