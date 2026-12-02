import OMAStatements.S_mo_312770
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312770.main := by
  intro s hs
  have hs0 : 0 < s.re := by linarith
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun i : ℕ => (1 : ℂ) * ((Real.exp (-((i : ℝ) + 1) * t) : ℝ) : ℂ))
        (((Real.exp t - 1 : ℝ) : ℂ)⁻¹) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hr0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have hr1 : Real.exp (-t) < 1 := by
      have h0 : Real.exp (-t) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      simpa using h0
    have he2 : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have h1 := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-t))
    have h2 : HasSum (fun i : ℕ => Real.exp (-((i : ℝ) + 1) * t)) ((Real.exp t - 1)⁻¹) := by
      have e1 : (fun i : ℕ => Real.exp (-((i : ℝ) + 1) * t))
          = fun i : ℕ => Real.exp (-t) * Real.exp (-t) ^ i := by
        funext i
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      have e2 : (Real.exp t - 1)⁻¹ = Real.exp (-t) * (1 - Real.exp (-t))⁻¹ := by
        rw [Real.exp_neg, ← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ he2]
      rw [e1, e2]
      exact h1
    have h3 := Complex.ofRealCLM.hasSum h2
    simpa using h3
  have hsum : Summable (fun i : ℕ => ‖(1 : ℂ)‖ / ((i : ℝ) + 1) ^ s.re) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs)
    have e3 : (fun i : ℕ => ‖(1 : ℂ)‖ / ((i : ℝ) + 1) ^ s.re)
        = fun i : ℕ => ((((i + 1 : ℕ) : ℝ)) ^ s.re)⁻¹ := by
      funext i
      simp [one_div]
    rw [e3]
    exact h
  have hmain := hasSum_mellin (a := fun _ : ℕ => (1 : ℂ)) (p := fun i : ℕ => (i : ℝ) + 1)
    (F := fun t : ℝ => (((Real.exp t - 1 : ℝ) : ℂ)⁻¹)) (s := s)
    (fun i => Or.inr (by show (0 : ℝ) < (i : ℝ) + 1; positivity)) hs0 hF hsum
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have h4 : mellin (fun t : ℝ => (((Real.exp t - 1 : ℝ) : ℂ)⁻¹)) s
      = Complex.Gamma s * riemannZeta s := by
    rw [← hmain.tsum_eq, hz, ← tsum_mul_left]
    congr 1
    funext i
    push_cast
    ring
  have h5 : mellin (fun t : ℝ => (((Real.exp t - 1 : ℝ) : ℂ)⁻¹)) s
      = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) / ((Real.exp t - 1 : ℝ) : ℂ) := by
    simp only [mellin, smul_eq_mul, div_eq_mul_inv]
  rw [← h5, h4]
  field_simp
