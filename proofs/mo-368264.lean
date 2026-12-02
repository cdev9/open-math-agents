import OMAStatements.S_mo_368264
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_368264.main := by
  refine ⟨3, X * (X ^ 2 + 1), ![Complex.I, -Complex.I, 0], by norm_num, ?_, ?_, ?_,
    MvPolynomial.X 0, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Complex.ext_iff] <;> norm_num at h
  · have hI : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
      rw [← C_mul, Complex.I_mul_I]; simp
    simp [Fin.prod_univ_three]
    linear_combination (X : ℂ[X]) * hI
  · intro h
    have hmem : Complex.I ∈ IntermediateField.adjoin ℚ (Set.range ![Complex.I, -Complex.I, 0]) :=
      IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨q, hq⟩ := hmem
    have him := congrArg Complex.im hq
    simp at him
  · unfold OMA.S_mo_368264.IsResolvent
    rw [MvPolynomial.aeval_X]
    apply le_antisymm
    · apply IntermediateField.adjoin.mono
      rintro _ rfl
      exact ⟨0, rfl⟩
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have hI : Complex.I ∈ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ) :=
        IntermediateField.subset_adjoin _ _ rfl
      fin_cases i
      · exact hI
      · exact neg_mem hI
      · exact zero_mem _
  · intro hinj
    have h := @hinj 1 (Equiv.swap 1 2)
      (by simp [OMA.S_mo_368264.conjValue, Equiv.swap_apply_def])
    have h2 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 1) h
    simp at h2
