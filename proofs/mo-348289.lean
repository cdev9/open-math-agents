import OMAStatements.S_mo_348289
import Mathlib

namespace OMA.Aux348289

open OMA.S_mo_348289

theorem dist_sq (s t : ℝ) :
    dist (γ s) (γ t) ^ 2 = 54 - 50 * Real.cos (s - t) - 4 * Real.cos (s - t) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp only [OMA.S_mo_348289.γ, Fin.sum_univ_four, Real.dist_eq, sq_abs]
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  have h2s := Real.sin_sq_add_cos_sq (2 * s)
  have h2t := Real.sin_sq_add_cos_sq (2 * t)
  have e1 := Real.cos_sub s t
  have e2 := Real.cos_sub (2 * s) (2 * t)
  have h2 : Real.cos (2 * s - 2 * t) = 2 * Real.cos (s - t) ^ 2 - 1 := by
    rw [show 2 * s - 2 * t = 2 * (s - t) by ring, Real.cos_two_mul]
  simp
  linear_combination 25 * hs + 25 * ht + h2s + h2t + 50 * e1 + 2 * e2 - 2 * h2

theorem dist_eq_iff (s t s' t' : ℝ) :
    dist (γ s) (γ t) = dist (γ s') (γ t') ↔ Real.cos (s - t) = Real.cos (s' - t') := by
  constructor
  · intro h
    have hD : 54 - 50 * Real.cos (s - t) - 4 * Real.cos (s - t) ^ 2
        = 54 - 50 * Real.cos (s' - t') - 4 * Real.cos (s' - t') ^ 2 := by
      rw [← dist_sq, ← dist_sq, h]
    have hprod : (Real.cos (s - t) - Real.cos (s' - t'))
        * (50 + 4 * (Real.cos (s - t) + Real.cos (s' - t'))) = 0 := by
      linear_combination (-1 : ℝ) * hD
    rcases mul_eq_zero.mp hprod with h1 | h1
    · linarith
    · exfalso
      linarith [Real.neg_one_le_cos (s - t), Real.neg_one_le_cos (s' - t')]
  · intro h
    have hsq : dist (γ s) (γ t) ^ 2 = dist (γ s') (γ t') ^ 2 := by
      rw [dist_sq, dist_sq, h]
    calc dist (γ s) (γ t) = Real.sqrt (dist (γ s) (γ t) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ = Real.sqrt (dist (γ s') (γ t') ^ 2) := by rw [hsq]
      _ = dist (γ s') (γ t') := Real.sqrt_sq dist_nonneg

theorem dγ_eq_iff (s t s' t' : ℝ) :
    dγ s t = dγ s' t' ↔ Real.cos (s - t) = Real.cos (s' - t') := by
  unfold OMA.S_mo_348289.dγ
  constructor
  · intro h
    have h29 : Real.sqrt 29 ≠ 0 := by positivity
    have h1 := mul_left_cancel₀ h29 h
    exact Real.arccos_injOn ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ h1
  · intro h
    rw [h]

end OMA.Aux348289

theorem OMA.solution : type_of% @OMA.S_mo_348289.main := by
  refine ⟨fun s t s' t' => (OMA.Aux348289.dist_eq_iff s t s' t').trans
    (OMA.Aux348289.dγ_eq_iff s t s' t').symm, ?_⟩
  rintro ⟨P, hfin, hP⟩
  have hγ0 : OMA.S_mo_348289.γ 0 = !₂[0, 5, 0, 1] := by
    simp [OMA.S_mo_348289.γ]
  have hγπ : OMA.S_mo_348289.γ Real.pi = !₂[0, -5, 0, 1] := by
    simp [OMA.S_mo_348289.γ]
  have hγa : OMA.S_mo_348289.γ (Real.pi / 2) = !₂[5, 0, 0, -1] := by
    unfold OMA.S_mo_348289.γ
    rw [show 2 * (Real.pi / 2) = Real.pi by ring]
    simp
  have hγb : OMA.S_mo_348289.γ (-(Real.pi / 2)) = !₂[-5, 0, 0, -1] := by
    unfold OMA.S_mo_348289.γ
    rw [show 2 * -(Real.pi / 2) = -Real.pi by ring]
    simp
  let v : Fin 3 → P.direction := ![
    ⟨OMA.S_mo_348289.γ Real.pi - OMA.S_mo_348289.γ 0,
      AffineSubspace.vsub_mem_direction (hP _) (hP _)⟩,
    ⟨OMA.S_mo_348289.γ (Real.pi / 2) - OMA.S_mo_348289.γ 0,
      AffineSubspace.vsub_mem_direction (hP _) (hP _)⟩,
    ⟨OMA.S_mo_348289.γ (-(Real.pi / 2)) - OMA.S_mo_348289.γ 0,
      AffineSubspace.vsub_mem_direction (hP _) (hP _)⟩]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • (OMA.S_mo_348289.γ Real.pi - OMA.S_mo_348289.γ 0)
        + g 1 • (OMA.S_mo_348289.γ (Real.pi / 2) - OMA.S_mo_348289.γ 0)
        + g 2 • (OMA.S_mo_348289.γ (-(Real.pi / 2)) - OMA.S_mo_348289.γ 0) = 0 := by
      have h := congrArg Subtype.val hg
      simpa [Fin.sum_univ_three, v] using h
    rw [hγ0, hγπ, hγa, hγb] at hg'
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) hg'
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) hg'
    have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 3) hg'
    simp at h0 h1 h3
    have hg1 : g 1 = 0 := by linarith
    have hg2 : g 2 = 0 := by linarith
    have hg0 : g 0 = 0 := by linarith
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega
