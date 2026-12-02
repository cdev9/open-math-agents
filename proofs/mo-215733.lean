import OMAStatements.S_mo_215733
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  intro n A hdet
  intro r I output x
  simp only [output, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, _, hk⟩, hx⟩
    exact ⟨hx, k, hk⟩
  · rintro ⟨hx, k, hk⟩
    refine ⟨⟨k, ?_, hk⟩, hx⟩
    simp only [I, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hinv : A⁻¹ *ᵥ x = fun i => (k i : ℝ) := by
      rw [← hk, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one),
        Matrix.one_mulVec]
    have hki : (k i : ℝ) = ∑ j, A⁻¹ i j * x j := by
      have h := congrFun hinv i
      simpa [Matrix.mulVec, dotProduct] using h.symm
    have habs : |(k i : ℝ)| ≤ ∑ j, |A⁻¹ i j| := by
      rw [hki]
      calc |∑ j, A⁻¹ i j * x j| ≤ ∑ j, |A⁻¹ i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |A⁻¹ i j| := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hx j)
    have h1 : |k i| ≤ ⌊∑ j, |A⁻¹ i j|⌋ := by
      rw [Int.le_floor]
      push_cast
      exact habs
    exact abs_le.mp h1
