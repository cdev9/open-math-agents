import OMAStatements.S_mo_176050
import Mathlib

namespace OMA.Aux176050

theorem hd1 : deriv (fun x : ℝ => Real.sin (Real.pi * x)) = fun x => Real.pi * Real.cos (Real.pi * x) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x)) (Real.cos (Real.pi * x) * (Real.pi * 1)) x :=
    ((hasDerivAt_id' x).const_mul Real.pi).sin
  rw [h.deriv]
  ring

theorem hd2 : deriv (fun x : ℝ => Real.pi * Real.cos (Real.pi * x))
    = fun x => -Real.pi ^ 2 * Real.sin (Real.pi * x) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => Real.pi * Real.cos (Real.pi * x))
      (Real.pi * (-Real.sin (Real.pi * x) * (Real.pi * 1))) x :=
    (((hasDerivAt_id' x).const_mul Real.pi).cos).const_mul Real.pi
  rw [h.deriv]
  ring

theorem hw : (fun x : ℝ => Real.sin (Real.pi * x) * Real.sin (Real.pi * x))
    = fun x => 1 / 2 - Real.cos (2 * Real.pi * x) / 2 := by
  funext x
  rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, ← Real.sin_sq_eq_half_sub]
  ring

theorem hd3 : deriv (fun x : ℝ => 1 / 2 - Real.cos (2 * Real.pi * x) / 2)
    = fun x => Real.pi * Real.sin (2 * Real.pi * x) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => 1 / 2 - Real.cos (2 * Real.pi * x) / 2)
      (-(-Real.sin (2 * Real.pi * x) * (2 * Real.pi * 1) / 2)) x :=
    ((((hasDerivAt_id' x).const_mul (2 * Real.pi)).cos).div_const 2).const_sub (1 / 2)
  rw [h.deriv]
  ring

theorem hd4 : deriv (fun x : ℝ => Real.pi * Real.sin (2 * Real.pi * x))
    = fun x => 2 * Real.pi ^ 2 * Real.cos (2 * Real.pi * x) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => Real.pi * Real.sin (2 * Real.pi * x))
      (Real.pi * (Real.cos (2 * Real.pi * x) * (2 * Real.pi * 1))) x :=
    (((hasDerivAt_id' x).const_mul (2 * Real.pi)).sin).const_mul Real.pi
  rw [h.deriv]
  ring

end OMA.Aux176050

theorem OMA.solution : type_of% @OMA.S_mo_176050.main := by
  have hu : OMA.S_mo_176050.IsDirichletEigenfunction (fun x : ℝ => Real.sin (Real.pi * x)) := by
    unfold OMA.S_mo_176050.IsDirichletEigenfunction
    refine ⟨?_, by simp, by simp, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, -Real.pi ^ 2, ?_⟩
    · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    · show Real.sin (Real.pi * (1 / 2)) ≠ 0
      rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      norm_num
    · intro x _
      simp only [OMA.Aux176050.hd1, OMA.Aux176050.hd2]
  refine ⟨fun x => Real.sin (Real.pi * x), fun x => Real.sin (Real.pi * x), hu, hu, ?_⟩
  intro hprod
  unfold OMA.S_mo_176050.IsDirichletEigenfunction at hprod
  obtain ⟨-, -, -, -, μ, hμ⟩ := hprod
  have hμ' : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (fun x : ℝ => Real.sin (Real.pi * x) * Real.sin (Real.pi * x))) x
        = μ * ((fun x : ℝ => Real.sin (Real.pi * x) * Real.sin (Real.pi * x)) x) := hμ
  rw [OMA.Aux176050.hw, OMA.Aux176050.hd3, OMA.Aux176050.hd4] at hμ'
  have e1 : 2 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (1 / 2))
      = μ * (1 / 2 - Real.cos (2 * Real.pi * (1 / 2)) / 2) := hμ' (1 / 2) ⟨by norm_num, by norm_num⟩
  have e2 : 2 * Real.pi ^ 2 * Real.cos (2 * Real.pi * (1 / 4))
      = μ * (1 / 2 - Real.cos (2 * Real.pi * (1 / 4)) / 2) := hμ' (1 / 4) ⟨by norm_num, by norm_num⟩
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi] at e1
  rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two] at e2
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith [pow_pos hpi 2]
