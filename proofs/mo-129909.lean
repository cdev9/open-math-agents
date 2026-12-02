import OMAStatements.S_mo_129909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129909.main := by
  intro R _ k m v j
  constructor
  · have h : OMA.S_mo_129909.detVec v j = ∑ r : Fin (k + 1), ((-1 : R) ^ (r : ℕ) *
        Matrix.det ((Matrix.of fun (r : Fin (k + 1)) (c : Fin k) => v r (j c)).submatrix
          r.succAbove id)) • v r := by
      funext i
      unfold OMA.S_mo_129909.detVec
      rw [Matrix.det_succ_column_zero]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro r _
      have e : (Matrix.of fun r c => v r ((Fin.cons i j : Fin (k + 1) → Fin m) c)).submatrix
          r.succAbove Fin.succ
          = (Matrix.of fun (r : Fin (k + 1)) (c : Fin k) => v r (j c)).submatrix r.succAbove id := by
        ext a b
        simp
      rw [e]
      simp only [Matrix.of_apply, Fin.cons_zero]
      ring
    rw [h]
    exact Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))
  · intro l
    unfold OMA.S_mo_129909.detVec
    apply Matrix.det_zero_of_column_eq (i := 0) (j := l.succ) (Fin.succ_ne_zero l).symm
    intro r
    simp
