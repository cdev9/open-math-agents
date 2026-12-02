import OMAStatements.S_mo_406553
import Mathlib

open scoped ComplexConjugate

namespace OMA.Aux406553

noncomputable def D (a : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![Complex.exp a, 0; 0, Complex.exp (-a)], by
    rw [Matrix.det_fin_two_of, ← Complex.exp_add]
    simp⟩

lemma D_00 (a : ℂ) : (D a : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.exp a := rfl
lemma D_01 (a : ℂ) : (D a : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := rfl
lemma D_10 (a : ℂ) : (D a : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := rfl
lemma D_11 (a : ℂ) : (D a : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = Complex.exp (-a) := rfl

lemma D_coe (a : ℂ) : (D a : Matrix (Fin 2) (Fin 2) ℂ)
    = !![Complex.exp a, 0; 0, Complex.exp (-a)] := rfl

lemma D_mul (a b : ℂ) : D a * D b = D (a + b) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, D_coe, D_coe, D_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_add]
  ring

lemma D_zero : D 0 = 1 := by
  apply Subtype.ext
  rw [D_coe, Matrix.SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma D_inv (a : ℂ) : (D a)⁻¹ = D (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [D_mul, add_neg_cancel, D_zero]

lemma D_unitary (b : ℂ) (hb : conj b = -b) :
    (D b : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, D_coe]
  have h1 : conj (Complex.exp b) = Complex.exp (-b) := by rw [← Complex.exp_conj, hb]
  have h2 : conj (Complex.exp (-b)) = Complex.exp b := by
    rw [← Complex.exp_conj, map_neg, hb, neg_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h1, h2, ← Complex.exp_add]

noncomputable def g1 (p : ℂ × ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ := D (p.1 * conj p.2)

noncomputable def g2 (p : ℂ × ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ := D (conj p.1 * p.2)

lemma key (h : ℂ × ℂ → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hSU : ∀ p, ((h p * (g1 p)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (p : ℂ × ℂ) :
    ‖(h p : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 + ‖(h p : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2
      = ‖Complex.exp (p.1 * conj p.2)‖ ^ 2 := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp (hSU p)).1
  have hH : (h p : Matrix (Fin 2) (Fin 2) ℂ)
      = ((h p * (g1 p)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
        * (g1 p : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right]
  have hprod : star (h p : Matrix (Fin 2) (Fin 2) ℂ) * (h p : Matrix (Fin 2) (Fin 2) ℂ)
      = star (g1 p : Matrix (Fin 2) (Fin 2) ℂ) * (g1 p : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hH, star_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (g1 p : Matrix (Fin 2) (Fin 2) ℂ), hU, Matrix.one_mul]
  have h00 := congrFun (congrFun hprod 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  simp only [Matrix.star_apply] at h00
  have e1 : (g1 p : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.exp (p.1 * conj p.2) := rfl
  have e2 : (g1 p : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := rfl
  rw [e1, e2, star_zero, zero_mul, add_zero] at h00
  simp only [Complex.star_def, Complex.conj_mul'] at h00
  exact_mod_cast h00

end OMA.Aux406553

theorem OMA.solution : type_of% @OMA.S_mo_406553.main := by
  refine ⟨OMA.Aux406553.g1, OMA.Aux406553.g1, OMA.Aux406553.g2, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    exact one_mem _
  · intro p
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, Matrix.SpecialLinearGroup.det_coe _⟩
    unfold OMA.Aux406553.g1 OMA.Aux406553.g2
    rw [OMA.Aux406553.D_inv, OMA.Aux406553.D_mul]
    apply OMA.Aux406553.D_unitary
    simp only [map_add, map_mul, map_neg, Complex.conj_conj]
    ring
  · intro w i j
    fin_cases i <;> fin_cases j
    · show Differentiable ℂ (fun z : ℂ => Complex.exp (z * conj w))
      fun_prop
    · show Differentiable ℂ (fun _ : ℂ => (0 : ℂ))
      fun_prop
    · show Differentiable ℂ (fun _ : ℂ => (0 : ℂ))
      fun_prop
    · show Differentiable ℂ (fun z : ℂ => Complex.exp (-(z * conj w)))
      fun_prop
  · intro z i j
    fin_cases i <;> fin_cases j
    · show Differentiable ℂ (fun w : ℂ => Complex.exp (conj z * w))
      fun_prop
    · show Differentiable ℂ (fun _ : ℂ => (0 : ℂ))
      fun_prop
    · show Differentiable ℂ (fun _ : ℂ => (0 : ℂ))
      fun_prop
    · show Differentiable ℂ (fun w : ℂ => Complex.exp (-(conj z * w)))
      fun_prop
  · rintro ⟨h, hdiff, hSU⟩
    have hkey := OMA.Aux406553.key h hSU
    have hline : Differentiable ℂ (fun t : ℂ => ((t, -t) : ℂ × ℂ)) := by fun_prop
    have hf0 : Differentiable ℂ (fun t : ℂ => (h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) :=
      (hdiff 0 0).comp hline
    have hf1 : Differentiable ℂ (fun t : ℂ => (h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) :=
      (hdiff 1 0).comp hline
    have hexp : ∀ t : ℂ, ‖Complex.exp (t * conj (-t))‖ ^ 2 ≤ 1 := by
      intro t
      rw [Complex.norm_exp]
      have hre : (t * conj (-t)).re ≤ 0 := by
        rw [Complex.mul_re]
        simp only [map_neg, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
        nlinarith [mul_self_nonneg t.re, mul_self_nonneg t.im]
      have h1 : Real.exp (t * conj (-t)).re ≤ 1 := Real.exp_le_one_iff.mpr hre
      have h0 : 0 ≤ Real.exp (t * conj (-t)).re := (Real.exp_pos _).le
      nlinarith
    have hb0 : Bornology.IsBounded
        (Set.range (fun t : ℂ => (h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 0 0)) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨1, ?_⟩
      rintro _ ⟨t, rfl⟩
      have h1 : ‖(h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2
          + ‖(h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2
          = ‖Complex.exp (t * conj (-t))‖ ^ 2 := hkey (t, -t)
      have h2 := hexp t
      nlinarith [norm_nonneg ((h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 0 0),
        sq_nonneg (‖(h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖),
        sq_nonneg (‖(h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ - 1)]
    have hb1 : Bornology.IsBounded
        (Set.range (fun t : ℂ => (h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨1, ?_⟩
      rintro _ ⟨t, rfl⟩
      have h1 : ‖(h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2
          + ‖(h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2
          = ‖Complex.exp (t * conj (-t))‖ ^ 2 := hkey (t, -t)
      have h2 := hexp t
      nlinarith [norm_nonneg ((h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 1 0),
        sq_nonneg (‖(h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖),
        sq_nonneg (‖(h (t, -t) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ - 1)]
    have hc0 : (h (1, -1) : Matrix (Fin 2) (Fin 2) ℂ) 0 0
        = (h (0, -0) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
      hf0.apply_eq_apply_of_bounded hb0 1 0
    have hc1 : (h (1, -1) : Matrix (Fin 2) (Fin 2) ℂ) 1 0
        = (h (0, -0) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 :=
      hf1.apply_eq_apply_of_bounded hb1 1 0
    have hk1 : ‖(h (1, -1) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2
        + ‖(h (1, -1) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2
        = ‖Complex.exp ((1 : ℂ) * conj (-(1 : ℂ)))‖ ^ 2 := hkey (1, -1)
    have hk0 : ‖(h (0, -0) : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2
        + ‖(h (0, -0) : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2
        = ‖Complex.exp ((0 : ℂ) * conj (-(0 : ℂ)))‖ ^ 2 := hkey (0, -0)
    rw [hc0, hc1, hk0] at hk1
    have e0 : ‖Complex.exp ((0 : ℂ) * conj (-(0 : ℂ)))‖ = 1 := by simp
    have e1 : ‖Complex.exp ((1 : ℂ) * conj (-(1 : ℂ)))‖ = Real.exp (-1) := by
      rw [Complex.norm_exp]
      simp
    rw [e0, e1] at hk1
    have hlt : Real.exp (-1) < 1 := by
      have h9 := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
      rwa [Real.exp_zero] at h9
    have hpos : 0 < Real.exp (-1) := Real.exp_pos _
    nlinarith
