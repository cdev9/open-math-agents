import OMAStatements.S_mo_407866
import Mathlib

open scoped ContDiff

namespace OMA.Aux407866

open OMA.S_mo_407866

lemma periodic_deriv {f : ℝ → ℝ} {T : ℝ} (h : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  have h1 : (fun y => f (y + T)) = f := funext h
  rw [← deriv_comp_add_const, h1]

lemma ibp (u v : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (a b : ℝ) :
    ∫ x in a..b, u x * deriv v x = u b * v b - u a * v a - ∫ x in a..b, deriv u x * v x := by
  obtain ⟨hud, hu1⟩ := contDiff_infty_iff_deriv.mp hu
  obtain ⟨hvd, hv1⟩ := contDiff_infty_iff_deriv.mp hv
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hud x).hasDerivAt) (fun x _ => (hvd x).hasDerivAt)
    (hu1.continuous.intervalIntegrable a b) (hv1.continuous.intervalIntegrable a b)

lemma symm_part (f g : ℝ → ℝ) (hf : sectionOnCircle f) (hg : sectionOnCircle g) :
    pairing (P f) g = pairing f (P g) := by
  obtain ⟨hfc, hfp⟩ := hf
  obtain ⟨hgc, hgp⟩ := hg
  obtain ⟨hfd, hf1⟩ := contDiff_infty_iff_deriv.mp hfc
  obtain ⟨hgd, hg1⟩ := contDiff_infty_iff_deriv.mp hgc
  have hf'p := periodic_deriv hfp
  have hg'p := periodic_deriv hgp
  have e1 : pairing (P f) g = ∫ x in (0 : ℝ)..period, g x * deriv (deriv f) x := by
    unfold pairing P
    exact intervalIntegral.integral_congr (fun x _ => mul_comm _ _)
  have e2 : pairing f (P g) = ∫ x in (0 : ℝ)..period, f x * deriv (deriv g) x := rfl
  rw [e1, e2, ibp g (deriv f) hgc hf1, ibp f (deriv g) hfc hg1]
  have b1 : g period = g 0 := by
    have h0 := hgp 0
    rwa [zero_add] at h0
  have b2 : deriv f period = deriv f 0 := by
    have h0 := hf'p 0
    rwa [zero_add] at h0
  have b3 : f period = f 0 := by
    have h0 := hfp 0
    rwa [zero_add] at h0
  have b4 : deriv g period = deriv g 0 := by
    have h0 := hg'p 0
    rwa [zero_add] at h0
  rw [b1, b2, b3, b4]
  have e3 : (∫ x in (0 : ℝ)..period, deriv g x * deriv f x) =
      ∫ x in (0 : ℝ)..period, deriv f x * deriv g x :=
    intervalIntegral.integral_congr (fun x _ => mul_comm _ _)
  rw [e3]
  ring

lemma neg_part : ¬ (∃ k : ℝ, 0 < k ∧ ∀ f, sectionOnCircle f →
    0 ≤ pairing (fun x => P f x + k * f x) f) := by
  rintro ⟨k, hk, H⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max k 1)
  have hnk : k < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have h0 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (n : ℝ) * x) ((n : ℝ) * 1) x :=
    fun x => (hasDerivAt_id' x).const_mul (n : ℝ)
  have hd1 : ∀ x : ℝ, HasDerivAt (fun x => Real.sin (n * x)) (n * Real.cos (n * x)) x := by
    intro x
    convert (h0 x).sin using 1
    ring
  have hd2 : ∀ x : ℝ, HasDerivAt (fun x => (n : ℝ) * Real.cos (n * x))
      (-((n : ℝ) ^ 2) * Real.sin (n * x)) x := by
    intro x
    have h2 := ((h0 x).cos).const_mul (n : ℝ)
    exact h2.congr_deriv (by ring)
  have hPx : ∀ x : ℝ, P (fun x => Real.sin (n * x)) x = -((n : ℝ) ^ 2) * Real.sin (n * x) := by
    intro x
    unfold P
    have e1 : deriv (fun x => Real.sin (n * x)) = fun x => n * Real.cos (n * x) :=
      funext fun x => (hd1 x).deriv
    rw [e1]
    exact (hd2 x).deriv
  have hsec : sectionOnCircle (fun x => Real.sin (n * x)) := by
    refine ⟨Real.contDiff_sin.comp (contDiff_const.mul contDiff_id), ?_⟩
    intro x
    show Real.sin (n * (x + period)) = Real.sin (n * x)
    unfold period
    rw [mul_add, Real.sin_add_nat_mul_two_pi]
  have h : 0 ≤ pairing (fun x => P (fun x => Real.sin (n * x)) x + k * Real.sin (n * x))
      (fun x => Real.sin (n * x)) := H _ hsec
  have e0 : pairing (fun x => P (fun x => Real.sin (n * x)) x + k * Real.sin (n * x))
      (fun x => Real.sin (n * x)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), (k - (n : ℝ) ^ 2) * (Real.sin (n * x)) ^ 2 := by
    unfold pairing period
    apply intervalIntegral.integral_congr
    intro x _
    show (P (fun x => Real.sin (n * x)) x + k * Real.sin (n * x)) * Real.sin (n * x) =
      (k - (n : ℝ) ^ 2) * (Real.sin (n * x)) ^ 2
    rw [hPx x]
    ring
  have hs : Real.sin (n * (2 * Real.pi)) = 0 := by
    rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  have hI : (∫ x in (0 : ℝ)..(2 * Real.pi), (Real.sin (n * x)) ^ 2) = Real.pi := by
    have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2 * Real.pi)
      (fun y => Real.sin y ^ 2) hn0
    refine h2.trans ?_
    rw [integral_sin_sq, hs, mul_zero, Real.sin_zero, smul_eq_mul]
    have h3 : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hn0
    linear_combination Real.pi * h3
  rw [e0, intervalIntegral.integral_const_mul, hI] at h
  have hlt : k < (n : ℝ) ^ 2 := by nlinarith
  have hneg : (k - (n : ℝ) ^ 2) * Real.pi < 0 :=
    mul_neg_of_neg_of_pos (by linarith) Real.pi_pos
  linarith

end OMA.Aux407866

theorem OMA.solution : type_of% @OMA.S_mo_407866.main :=
  ⟨OMA.Aux407866.symm_part, OMA.Aux407866.neg_part⟩
