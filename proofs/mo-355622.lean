import OMAStatements.S_mo_355622
import Mathlib

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355622.main) := by
  intro h
  let H : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := fun p c => if p.2 = 1 ∧ p.1 = c then 1 else 0
  let W : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := fun i p => if p.2 = 0 ∧ p.1 = i then 1 else 0
  have hHH : Hᵀ * H = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [H, Matrix.one_apply]
  have hWW : W * Wᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.one_apply]
  have hWH : W * H = 0 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [W, H]
  have hH : H.rank = min (2 * 2) 2 := by
    have h1 : (Hᵀ * H).rank ≤ H.rank := Matrix.rank_mul_le_right _ _
    rw [hHH, Matrix.rank_one, Fintype.card_fin] at h1
    have h2 : H.rank ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_width H
    rw [Fintype.card_fin] at h2
    have h3 : min (2 * 2) 2 = 2 := by norm_num
    rw [h3]
    omega
  have hW : W.rank = 2 := by
    have h1 : (W * Wᵀ).rank ≤ W.rank := Matrix.rank_mul_le_left _ _
    rw [hWW, Matrix.rank_one, Fintype.card_fin] at h1
    have h2 : W.rank ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_height W
    rw [Fintype.card_fin] at h2
    omega
  have hblock : ∀ i j : Fin 2, ∀ u : Fin 2, i ≠ j → W i (j, u) = 0 := by
    intro i j u hij
    show (if (j, u).2 = 0 ∧ (j, u).1 = i then (1 : ℝ) else 0) = 0
    rw [if_neg]
    rintro ⟨_, h2⟩
    exact hij h2.symm
  have key := h 2 2 2 (by norm_num) (by norm_num) (by norm_num) H hH W hW hblock
  rw [hWH, Matrix.rank_zero] at key
  norm_num at key
