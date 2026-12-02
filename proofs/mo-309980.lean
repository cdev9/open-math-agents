import OMAStatements.S_mo_309980
import Mathlib

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309980.main) := by
  intro h
  have v2 : ∀ {α : Type} (a b c : α), (![a, b, c] : Fin 3 → α) 2 = c := fun _ _ _ => rfl
  have hA := h 3 !![0, 0, 1; 1, 0, 1; 2, 1, 0]
    (by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [v2])
    (by
      intro i
      fin_cases i <;> norm_num [v2])
    (by
      rw [Matrix.det_fin_three]
      have e00 : (!![0, 0, 1; 1, 0, 1; 2, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 0 := rfl
      have e01 : (!![0, 0, 1; 1, 0, 1; 2, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = 0 := rfl
      have e02 : (!![0, 0, 1; 1, 0, 1; 2, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) 0 2 = 1 := rfl
      have e10 : (!![0, 0, 1; 1, 0, 1; 2, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 1 := rfl
      have e11 : (!![0, 0, 1; 1, 0, 1; 2, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = 0 := rfl
      have e12 : (!![0, 0, 1; 1, 0, 1; 2, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 1 := rfl
      have e20 : (!![0, 0, 1; 1, 0, 1; 2, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = 2 := rfl
      have e21 : (!![0, 0, 1; 1, 0, 1; 2, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) 2 1 = 1 := rfl
      have e22 : (!![0, 0, 1; 1, 0, 1; 2, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 0 := rfl
      rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
      norm_num)
  have hx : ∃ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) ∧
      (!![0, 0, 1; 1, 0, 1; 2, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = fun _ => 1 := by
    refine ⟨![0, 1, 1], ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [v2]
    · funext i
      fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v2]
  apply hA.mp hx
  refine ⟨![-1, 2, 0], ?_, ?_⟩
  · norm_num [Fin.sum_univ_three, v2]
  · intro i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v2]
