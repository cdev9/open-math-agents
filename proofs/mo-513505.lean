import OMAStatements.S_mo_513505
import Mathlib

open Metric Set in
theorem OMA.solution : type_of% @OMA.S_mo_513505.main := by
  intro a b C r h
  intro x hx y hy u v hu hv huv
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨t, ht, hyt⟩ := hy
  refine ⟨u * s + v * t, ?_, ?_⟩
  · exact (convex_Icc a b) hs ht hu hv huv
  · have hxs' : ‖x - C s‖ ≤ r s := by
      rw [← dist_eq_norm]; exact mem_closedBall.mp hxs
    have hyt' : ‖y - C t‖ ≤ r t := by
      rw [← dist_eq_norm]; exact mem_closedBall.mp hyt
    rw [mem_closedBall, dist_eq_norm]
    have h1 := h s hs t ht u v hu hv huv
    have h2 : u • x + v • y - C (u * s + v * t) =
        u • (x - C s) + v • (y - C t) + (u • C s + v • C t - C (u * s + v * t)) := by
      simp only [smul_sub]; abel
    rw [h2]
    have h3 : ‖u • (x - C s)‖ = u * ‖x - C s‖ := by
      rw [norm_smul, Real.norm_of_nonneg hu]
    have h4 : ‖v • (y - C t)‖ = v * ‖y - C t‖ := by
      rw [norm_smul, Real.norm_of_nonneg hv]
    have h5 := mul_le_mul_of_nonneg_left hxs' hu
    have h6 := mul_le_mul_of_nonneg_left hyt' hv
    have h7 : ‖u • (x - C s) + v • (y - C t) + (u • C s + v • C t - C (u * s + v * t))‖ ≤
        ‖u • (x - C s)‖ + ‖v • (y - C t)‖ + ‖u • C s + v • C t - C (u * s + v * t)‖ :=
      norm_add₃_le
    linarith
