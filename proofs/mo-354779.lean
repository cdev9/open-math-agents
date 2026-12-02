import OMAStatements.S_mo_354779
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354779.main := by
  intro n aPlus aMinus c hpos
  constructor
  · intro h u v hu hv
    have h0 := h (u - v)
    have hle : ∑ i, (if 0 ≤ (u - v) i then aPlus i else aMinus i) * ((u - v) i) ^ 2
        ≤ ∑ i, (aPlus i * (u i) ^ 2 + aMinus i * (v i) ^ 2) := by
      refine Finset.sum_le_sum ?_
      intro i _
      have hui := hu i
      have hvi := hv i
      have hp := (hpos i).1
      have hm := (hpos i).2
      simp only [Pi.sub_apply]
      split_ifs with hc
      · have h1 : 0 ≤ aPlus i * (v i * (2 * u i - v i)) :=
          mul_nonneg hp.le (mul_nonneg hvi (by linarith))
        have h2 : 0 ≤ aMinus i * (v i) ^ 2 := mul_nonneg hm.le (sq_nonneg _)
        nlinarith [h1, h2]
      · have hc' : u i - v i < 0 := not_le.mp hc
        have h1 : 0 ≤ aMinus i * (u i * (2 * v i - u i)) :=
          mul_nonneg hm.le (mul_nonneg hui (by linarith))
        have h2 : 0 ≤ aPlus i * (u i) ^ 2 := mul_nonneg hp.le (sq_nonneg _)
        nlinarith [h1, h2]
    linarith
  · intro h x
    have h0 : 0 ≤ OMA.S_mo_354779.offDiagonal c
        ((fun i => max (x i) 0) - (fun i => max (-x i) 0))
        + ∑ i, (aPlus i * (max (x i) 0) ^ 2 + aMinus i * (max (-x i) 0) ^ 2) :=
      h _ _ (fun i => le_max_right _ _) (fun i => le_max_right _ _)
    have hx : ((fun i => max (x i) 0) - (fun i => max (-x i) 0) : Fin n → ℝ) = x := by
      funext i
      simp only [Pi.sub_apply]
      rcases le_total 0 (x i) with hc | hc
      · rw [max_eq_left hc, max_eq_right (by linarith)]
        ring
      · rw [max_eq_right hc, max_eq_left (by linarith)]
        ring
    have heq : ∑ i, (aPlus i * (max (x i) 0) ^ 2 + aMinus i * (max (-x i) 0) ^ 2)
        = ∑ i, (if 0 ≤ x i then aPlus i else aMinus i) * (x i) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      split_ifs with hc
      · rw [max_eq_left hc, max_eq_right (by linarith)]
        ring
      · have hc' : x i < 0 := not_le.mp hc
        rw [max_eq_right hc'.le, max_eq_left (by linarith)]
        ring
    rw [hx, heq] at h0
    exact h0
