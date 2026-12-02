import OMAStatements.S_mo_327206
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_327206.main := by
  intro X _ μ _ S f hfS hS hf01
  have hfL : MemLp (f : X → ℝ) 2 μ := Lp.memLp f
  have hh2 : MemLp (fun x => 2 * f x - 1) 2 μ := (hfL.const_mul 2).sub (memLp_const 1)
  have hh : Integrable (fun x => 2 * f x - 1) μ := hh2.integrable (by norm_num)
  have hbd : ∀ g ∈ S, ∀ᵐ x ∂μ, ‖g x‖ ≤ (1 : ℝ) := by
    intro g hg
    filter_upwards [hS g hg] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨fun x => 2 * f x - 1, hh, ?_⟩
  intro g hgS hgf
  show (∫ x, g x * (2 * f x - 1) ∂μ) < ∫ x, f x * (2 * f x - 1) ∂μ
  have ig : Integrable (fun x => g x * (2 * f x - 1)) μ :=
    hh.bdd_mul (Lp.aestronglyMeasurable g) (hbd g hgS)
  have iff' : Integrable (fun x => f x * (2 * f x - 1)) μ :=
    hh.bdd_mul (Lp.aestronglyMeasurable f) (hbd f hfS)
  have hnn : 0 ≤ᵐ[μ] fun x => f x * (2 * f x - 1) - g x * (2 * f x - 1) := by
    filter_upwards [hS g hgS, hf01] with x hx hfx
    rcases hfx with h0 | h1
    · simp only [Pi.zero_apply, h0]
      nlinarith [hx.1, hx.2]
    · simp only [Pi.zero_apply, h1]
      nlinarith [hx.1, hx.2]
  have hint : Integrable (fun x => f x * (2 * f x - 1) - g x * (2 * f x - 1)) μ := iff'.sub ig
  have hsub : ∫ x, (f x * (2 * f x - 1) - g x * (2 * f x - 1)) ∂μ =
      (∫ x, f x * (2 * f x - 1) ∂μ) - ∫ x, g x * (2 * f x - 1) ∂μ := integral_sub iff' ig
  have hge : 0 ≤ ∫ x, (f x * (2 * f x - 1) - g x * (2 * f x - 1)) ∂μ :=
    integral_nonneg_of_ae hnn
  by_contra hcon
  rw [not_lt] at hcon
  have hzero : ∫ x, (f x * (2 * f x - 1) - g x * (2 * f x - 1)) ∂μ = 0 := by linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  apply hgf
  apply Lp.ext
  filter_upwards [hae, hS g hgS, hf01] with x hx hgx hfx
  simp only [Pi.zero_apply] at hx
  rcases hfx with h0 | h1
  · rw [h0] at hx ⊢
    linarith
  · rw [h1] at hx ⊢
    linarith
