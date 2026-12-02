import OMAStatements.S_mo_253322
import Mathlib

namespace OMA.Aux253322

lemma re_chern {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (h : E → ℝ) (z v : E) :
    (OMA.S_mo_253322.chernForm h z v).re = fderiv ℝ h z v / (2 * h z) := by
  unfold OMA.S_mo_253322.chernForm
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

end OMA.Aux253322

theorem OMA.solution : type_of% @OMA.S_mo_253322.main := by
  constructor
  · intro E _ _ h hd hpos
    constructor
    · intro hc
      have hf : ∀ z, fderiv ℝ h z = 0 := by
        intro z
        ext v
        have h1 := congrArg Complex.re (hc z v)
        rw [OMA.Aux253322.re_chern] at h1
        simp only [Complex.zero_re] at h1
        have hz := hpos z
        have h2 : (2 * h z) ≠ 0 := by positivity
        rw [div_eq_zero_iff] at h1
        rcases h1 with h1 | h1
        · simpa using h1
        · exact absurd h1 h2
      exact ⟨h 0, fun z => is_const_of_fderiv_eq_zero hd hf z 0⟩
    · rintro ⟨c, hc⟩ z v
      have hh : h = fun _ => c := funext hc
      subst hh
      simp [OMA.S_mo_253322.chernForm]
  · refine ⟨fun z => Real.exp z.re, ?_, fun z => Real.exp_pos _, 0, 1, ?_⟩
    · exact Real.contDiff_exp.comp Complex.reCLM.contDiff
    · intro hc
      have h1 := congrArg Complex.re hc
      rw [OMA.Aux253322.re_chern] at h1
      have hfd : HasFDerivAt (fun z : ℂ => Real.exp z.re)
          (Real.exp (0 : ℂ).re • Complex.reCLM) 0 :=
        (Real.hasDerivAt_exp (0 : ℂ).re).comp_hasFDerivAt 0 Complex.reCLM.hasFDerivAt
      rw [hfd.fderiv] at h1
      simp at h1
