import OMAStatements.S_mo_75127
import Mathlib

namespace OMA.Aux75127

def S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {M | ((M 1 0 : ℤ) : ZMod 5) = 0 ∧
    (((M 0 0 : ℤ) : ZMod 5) = 1 ∨ ((M 0 0 : ℤ) : ZMod 5) = -1)}
  mul_mem' := by
    intro M N hM hN
    obtain ⟨hM1, hM2⟩ := hM
    obtain ⟨hN1, hN2⟩ := hN
    simp only [Set.mem_setOf_eq, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    rw [hM1, hN1]
    constructor
    · simp
    · rcases hM2 with h | h <;> rcases hN2 with h' | h' <;> rw [h, h'] <;> simp
  one_mem' := by
    simp

lemma mem_S (M : Matrix (Fin 2) (Fin 2) ℤ) : M ∈ S ↔ ((M 1 0 : ℤ) : ZMod 5) = 0 ∧
    (((M 0 0 : ℤ) : ZMod 5) = 1 ∨ ((M 0 0 : ℤ) : ZMod 5) = -1) := Iff.rfl

end OMA.Aux75127

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75127.main) := by
  intro h
  have hP := h !![2, -1; 5, -2] !![-2, 5; -1, 2]
    (by rw [Matrix.det_fin_two_of]; norm_num)
    (by rw [Matrix.det_fin_two_of]; norm_num)
    (by simp [OMA.S_mo_75127.smithForm, Matrix.mul_fin_two])
  have hle : Submonoid.closure OMA.S_mo_75127.elementary ≤ OMA.Aux75127.S := by
    rw [Submonoid.closure_le]
    intro M hM
    unfold OMA.S_mo_75127.elementary at hM
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine (OMA.Aux75127.mem_S _).mpr ⟨?_, ?_⟩ <;> simp <;> decide
  have h2 := (OMA.Aux75127.mem_S _).mp (hle hP)
  obtain ⟨_, h3⟩ := h2
  have h4 : ¬ (((2 : ℤ) : ZMod 5) = 1 ∨ ((2 : ℤ) : ZMod 5) = -1) := by decide
  apply h4
  simpa using h3
