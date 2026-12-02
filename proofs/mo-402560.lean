import OMAStatements.S_mo_402560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402560.main := by
  refine ⟨Ideal.span {(Polynomial.X - Polynomial.C 1 : Polynomial ℂ)}, ?_, ?_⟩
  · intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    exact Polynomial.not_isUnit_X_sub_C 1 htop
  · intro f hf hper hJ
    have hP := hJ (Polynomial.X - Polynomial.C 1) (Ideal.subset_span (Set.mem_singleton _))
    have hdeg : (Polynomial.X - Polynomial.C (1 : ℂ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C 1
    have hderiv : ∀ t, deriv f t = f t := by
      intro t
      have h1 := hP t
      rw [hdeg] at h1
      simp [Finset.sum_range_succ, Polynomial.coeff_one] at h1
      first
        | linear_combination h1
        | linear_combination -h1
        | exact h1
        | exact h1.symm
    have hdiff : Differentiable ℝ f := (hf 1).differentiable (by norm_num)
    have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-s) • f s) 0 t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * -1) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have h2 : HasDerivAt f (f t) t := by
        have h := (hdiff t).hasDerivAt
        rwa [hderiv t] at h
      have h3 : HasDerivAt (fun s : ℝ => Real.exp (-s) • f s)
          (Real.exp (-t) • f t + (Real.exp (-t) * -1) • f t) t := h1.smul h2
      have h4 : Real.exp (-t) • f t + (Real.exp (-t) * -1) • f t = 0 := by
        rw [mul_neg_one, neg_smul, add_neg_cancel]
      rw [h4] at h3
      exact h3
    have hconst : ∀ t : ℝ, Real.exp (-t) • f t = Real.exp (-0) • f 0 := by
      intro t
      exact is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
        (fun s => (hg s).deriv) t 0
    have h0 : f 0 = 0 := by
      have h1 := hconst 1
      have h2 : f 1 = f 0 := by
        have h := hper 0
        simpa using h
      rw [h2] at h1
      simp only [neg_zero, Real.exp_zero, one_smul] at h1
      have h3 : Real.exp (-1) < 1 := by
        rw [Real.exp_lt_one_iff]; norm_num
      have h4 : (Real.exp (-1) - 1) • f 0 = 0 := by
        rw [sub_smul, h1, one_smul, sub_self]
      rcases smul_eq_zero.mp h4 with h5 | h5
      · linarith
      · exact h5
    funext t
    have h1 := hconst t
    rw [h0] at h1
    simp only [smul_zero] at h1
    rcases smul_eq_zero.mp h1 with h5 | h5
    · exact absurd h5 (Real.exp_pos _).ne'
    · exact h5
