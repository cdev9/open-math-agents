import OMAStatements.S_mo_302401
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302401.main := by
  intro x hx0 hxs
  have key : ∀ s : ℝ, 0 < s → ∀ c y : ℝ, c ≤ y →
      OMA.S_mo_302401.betValue s c y = 1 - (1 + s) * c := by
    intro s hs c y hcy
    unfold OMA.S_mo_302401.betValue
    rw [max_eq_left (by linarith), min_eq_left hcy]
    ring
  constructor
  · constructor
    · intro h s hs
      have h1 := h s hs
      rw [key s hs _ _ (hxs s hs).2] at h1
      unfold OMA.S_mo_302401.checkValue at h1
      have hne : (1 + s) ≠ 0 := ne_of_gt (by linarith)
      rw [eq_div_iff hne]
      linarith
    · intro h s hs
      rw [key s hs _ _ (hxs s hs).2, h s hs]
      unfold OMA.S_mo_302401.checkValue
      have hne : (1 + s) ≠ 0 := ne_of_gt (by linarith)
      field_simp
  · intro h y hy s hs
    have hc : x s ≤ y := le_trans (hxs s hs).2 hy.1
    rw [key s hs _ _ hc, h s hs]
    unfold OMA.S_mo_302401.checkValue
    have hne : (1 + s) ≠ 0 := ne_of_gt (by linarith)
    field_simp
    ring
