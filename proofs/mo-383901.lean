import OMAStatements.S_mo_383901
import Mathlib

namespace OMA.Aux383901

open Filter in
theorem no_level (S : Set (ℝ × ℝ)) (hx : ∀ t : ℝ, (t, (0:ℝ)) ∈ S) (hy : ∀ t : ℝ, ((0:ℝ), t) ∈ S)
    (hd : ∀ t : ℝ, t ≠ 0 → (t, t) ∉ S) (c : ℕ) :
    ¬ OMA.S_mo_383901.IsRegularLevelSetAt S (0, 0) c := by
  rintro ⟨U, hU, h0, F, hF, hsurj, hSU⟩
  have hFzero : ∀ q ∈ U, q ∈ S → F q = 0 := by
    intro q hqU hqS
    have hq : q ∈ S ∩ U := ⟨hqS, hqU⟩
    rw [hSU] at hq
    exact hq.2
  have hev : ∀ v : ℝ × ℝ, ∀ᶠ t : ℝ in nhds 0, t • v ∈ U := by
    intro v
    have hcont : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    have hpre : (fun t : ℝ => t • v) ⁻¹' U ∈ nhds (0:ℝ) := by
      apply hcont.continuousAt.preimage_mem_nhds
      have e : (0:ℝ) • v = (0, 0) := by
        rw [zero_smul]
        rfl
      show U ∈ nhds ((0:ℝ) • v)
      rw [e]
      exact hU.mem_nhds h0
    exact hpre
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    have hne : ∃ t : ℝ, t ≠ 0 ∧ t • ((1:ℝ), (1:ℝ)) ∈ U := by
      have h1 : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, t • ((1:ℝ), (1:ℝ)) ∈ U :=
        (hev (1, 1)).filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, t ∈ ({0}ᶜ : Set ℝ) := eventually_mem_nhdsWithin
      obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
      exact ⟨t, ht2, ht1⟩
    obtain ⟨t, ht0, htU⟩ := hne
    have hq : t • ((1:ℝ), (1:ℝ)) ∈ S := by
      have hq' : t • ((1:ℝ), (1:ℝ)) ∈ S ∩ U := by
        rw [hSU]
        exact ⟨htU, Subsingleton.elim _ _⟩
      exact hq'.1
    have e : t • ((1:ℝ), (1:ℝ)) = (t, t) := by simp
    rw [e] at hq
    exact hd t ht0 hq
  · have hdiff : DifferentiableAt ℝ F (0, 0) := by
      have hdo : DifferentiableOn ℝ F U := by
        first
          | exact hF.differentiableOn le_rfl
          | exact hF.differentiableOn one_ne_zero
          | exact hF.differentiableOn (by norm_num)
      exact hdo.differentiableAt (hU.mem_nhds h0)
    have hasF := hdiff.hasFDerivAt
    have hdir : ∀ v : ℝ × ℝ, (∀ t : ℝ, t • v ∈ S) → fderiv ℝ F (0, 0) v = 0 := by
      intro v hv
      have hγ : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        have h := (hasDerivAt_id (0:ℝ)).smul_const v
        simpa using h
      have hasF' : HasFDerivAt F (fderiv ℝ F (0, 0)) ((fun t : ℝ => t • v) 0) := by
        have e : (0:ℝ) • v = (0, 0) := by
          rw [zero_smul]
          rfl
        show HasFDerivAt F (fderiv ℝ F (0, 0)) ((0:ℝ) • v)
        rw [e]
        exact hasF
      have hcomp := hasF'.comp_hasDerivAt (0:ℝ) hγ
      have hzero : (F ∘ fun t : ℝ => t • v) =ᶠ[nhds 0] fun _ => (0 : Fin c → ℝ) := by
        filter_upwards [hev v] with t ht
        exact hFzero _ ht (hv t)
      have hconst : HasDerivAt (fun _ : ℝ => (0 : Fin c → ℝ)) 0 0 := hasDerivAt_const 0 0
      have h2 := hconst.congr_of_eventuallyEq hzero
      exact hcomp.unique h2
    have hfx := hdir (1, 0) (by
      intro t
      have h := hx t
      simpa using h)
    have hfy := hdir (0, 1) (by
      intro t
      have h := hy t
      simpa using h)
    have hall : ∀ w : ℝ × ℝ, fderiv ℝ F (0, 0) w = 0 := by
      intro w
      have e : w = w.1 • ((1:ℝ), (0:ℝ)) + w.2 • ((0:ℝ), (1:ℝ)) := by
        ext <;> simp
      rw [e, map_add, map_smul, map_smul, hfx, hfy]
      simp
    obtain ⟨w, hw⟩ := hsurj (fun _ => 1)
    rw [hall w] at hw
    have h1 := congrFun hw ⟨0, hc⟩
    simp at h1

end OMA.Aux383901

theorem OMA.solution : type_of% @OMA.S_mo_383901.main := by
  refine ⟨{ toFun := fun p => (p.1 * Real.exp p.2, p.2)
            invFun := fun p => (p.1 * Real.exp (-p.2), p.2)
            left_inv := ?_
            right_inv := ?_ }, ?_, ?_, (0, 0), ?_, ?_⟩
  · intro p
    refine Prod.ext ?_ rfl
    show p.1 * Real.exp p.2 * Real.exp (-p.2) = p.1
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · intro p
    refine Prod.ext ?_ rfl
    show p.1 * Real.exp (-p.2) * Real.exp p.2 = p.1
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · show ContDiff ℝ _ (fun p : ℝ × ℝ => (p.1 * Real.exp p.2, p.2))
    first
      | fun_prop
      | exact (contDiff_fst.mul (Real.contDiff_exp.comp contDiff_snd)).prodMk contDiff_snd
  · show ContDiff ℝ _ (fun p : ℝ × ℝ => (p.1 * Real.exp (-p.2), p.2))
    first
      | fun_prop
      | exact (contDiff_fst.mul (Real.contDiff_exp.comp contDiff_snd.neg)).prodMk contDiff_snd
  · show ((0:ℝ) * Real.exp 0, (0:ℝ)) = (0, 0)
    rw [zero_mul]
  · intro c
    apply OMA.Aux383901.no_level
    · intro t
      show (t * Real.exp 0, (0:ℝ)) = (t, 0)
      rw [Real.exp_zero, mul_one]
    · intro t
      show ((0:ℝ) * Real.exp t, t) = (0, t)
      rw [zero_mul]
    · intro t ht h
      have h' : (t * Real.exp t, t) = (t, t) := h
      have h1 : t * Real.exp t = t := congrArg Prod.fst h'
      have h2 : Real.exp t = 1 := mul_left_cancel₀ ht (h1.trans (mul_one t).symm)
      have h3 : t = 0 := by simpa using h2
      exact ht h3
