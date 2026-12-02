import OMAStatements.S_mo_285611
import Mathlib

namespace OMA.Aux285611

theorem key {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hball : ∀ (x y : E) (r s : ℝ), 0 < r → 0 < s →
      (Metric.ball x r ∩ Metric.ball y s = ∅ ∨
        ∃ (z : E) (t : ℝ), 0 < t ∧ Metric.ball x r ∩ Metric.ball y s = Metric.ball z t))
    (u w : E) (h1 : ‖w + u‖ < 1) (h2 : ‖w - u‖ < 1) : ‖u‖ + ‖w‖ < 1 := by
  by_cases hw : w = 0
  · subst hw
    simpa using h1
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hw1 : ‖w‖ < 1 := by
    have h3 : ‖(2 : ℝ) • w‖ ≤ ‖w + u‖ + ‖w - u‖ := by
      have h4 : (2 : ℝ) • w = (w + u) + (w - u) := by
        rw [two_smul]
        abel
      rw [h4]
      exact norm_add_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
    linarith
  have memS : ∀ q : E, q ∈ Metric.ball (0 : E) 1 ∩ Metric.ball ((2 : ℝ) • w) 1 ↔
      ‖q‖ < 1 ∧ ‖q - (2 : ℝ) • w‖ < 1 := by
    intro q
    rw [Set.mem_inter_iff, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, sub_zero]
  have hp : w + u ∈ Metric.ball (0 : E) 1 ∩ Metric.ball ((2 : ℝ) • w) 1 := by
    rw [memS]
    refine ⟨h1, ?_⟩
    have h4 : w + u - (2 : ℝ) • w = -(w - u) := by
      rw [two_smul]
      abel
    rw [h4, norm_neg]
    exact h2
  rcases hball 0 ((2 : ℝ) • w) 1 1 one_pos one_pos with hempty | ⟨z, t, ht, hS⟩
  · rw [hempty] at hp
    exact absurd hp (Set.notMem_empty _)
  have hSB : ∀ q : E, (‖q‖ < 1 ∧ ‖q - (2 : ℝ) • w‖ < 1) ↔ ‖q - z‖ < t := by
    intro q
    rw [← memS, hS, Metric.mem_ball, dist_eq_norm]
  have hsym : ∀ q : E, ‖q - z‖ < t → ‖(2 : ℝ) • w - q - z‖ < t := by
    intro q hq
    rw [← hSB] at hq ⊢
    refine ⟨?_, ?_⟩
    · have h4 : (2 : ℝ) • w - q = -(q - (2 : ℝ) • w) := by abel
      rw [h4, norm_neg]
      exact hq.2
    · have h4 : (2 : ℝ) • w - q - (2 : ℝ) • w = -q := by abel
      rw [h4, norm_neg]
      exact hq.1
  have hz : z = w := by
    by_contra hne
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ‖z - w‖ := ⟨_, rfl⟩
    have hδ : 0 < δ := by
      rw [hδdef]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨s, hs0, hst, hs2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 2 * δ + s := by
      refine ⟨max (t - 2 * δ) (t / 2), ?_, ?_, ?_⟩
      · exact le_trans (by linarith) (le_max_right _ _)
      · exact max_lt (by linarith) (by linarith)
      · have h5 := le_max_left (t - 2 * δ) (t / 2)
        linarith
    have hq : ‖(z + (s / δ) • (z - w)) - z‖ < t := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs0 hδ.le),
        ← hδdef, div_mul_cancel₀ _ hδ.ne']
      exact hst
    have hq' := hsym _ hq
    have h6 : (2 : ℝ) • w - (z + (s / δ) • (z - w)) - z = -((2 + s / δ) • (z - w)) := by
      rw [add_smul, two_smul, two_smul]
      abel
    have h7 : (0 : ℝ) ≤ 2 + s / δ := by positivity
    rw [h6, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg h7, ← hδdef] at hq'
    have h8 : (2 + s / δ) * δ = 2 * δ + s := by
      field_simp
    rw [h8] at hq'
    linarith
  subst hz
  have ht1 : t ≤ 1 - ‖z‖ := by
    by_contra hlt
    rw [not_le] at hlt
    have hq : ‖(1 / ‖z‖) • z - z‖ < t := by
      have h4 : (1 / ‖z‖) • z - z = ((1 - ‖z‖) / ‖z‖) • z := by
        rw [sub_div, div_self hwpos.ne', sub_smul, one_smul]
      rw [h4, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by linarith) hwpos.le), div_mul_cancel₀ _ hwpos.ne']
      exact hlt
    rw [← hSB] at hq
    have h1' := hq.1
    have h9 : (0 : ℝ) < 1 / ‖z‖ := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h9, one_div, inv_mul_cancel₀ hwpos.ne'] at h1'
    exact lt_irrefl _ h1'
  have hu : ‖(z + u) - z‖ < t := by
    rw [← hSB, ← memS]
    exact hp
  rw [add_sub_cancel_left] at hu
  linarith

end OMA.Aux285611

open OMA.Aux285611 in
theorem OMA.solution : type_of% @OMA.S_mo_285611.main := by
  intro E _ _
  constructor
  · intro hball
    rw [rank_le_one_iff]
    by_contra hno
    push_neg at hno
    obtain ⟨u, hu⟩ := hno 0
    have hu0 : u ≠ 0 := fun h => hu 0 (by rw [smul_zero, h])
    obtain ⟨w, hw⟩ := hno u
    have hw0 : w ≠ 0 := fun h => hw 0 (by rw [zero_smul, h])
    have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    obtain ⟨u1, hu1def⟩ : ∃ u1 : E, u1 = (1 / ‖u‖) • u := ⟨_, rfl⟩
    obtain ⟨w1, hw1def⟩ : ∃ w1 : E, w1 = (1 / ‖w‖) • w := ⟨_, rfl⟩
    have hu1 : ‖u1‖ = 1 := by
      have h9 : (0 : ℝ) < 1 / ‖u‖ := by positivity
      rw [hu1def, norm_smul, Real.norm_eq_abs, abs_of_pos h9, one_div, inv_mul_cancel₀ hupos.ne']
    have hw1 : ‖w1‖ = 1 := by
      have h9 : (0 : ℝ) < 1 / ‖w‖ := by positivity
      rw [hw1def, norm_smul, Real.norm_eq_abs, abs_of_pos h9, one_div, inv_mul_cancel₀ hwpos.ne']
    have h4 : ‖w‖ • w1 = w := by
      rw [hw1def, smul_smul, mul_one_div, div_self hwpos.ne', one_smul]
    have hA : 0 < ‖w1 + u1‖ := by
      rw [norm_pos_iff]
      intro h
      have h3 : w1 = -u1 := eq_neg_of_add_eq_zero_left h
      apply hw (-(‖w‖ / ‖u‖))
      calc (-(‖w‖ / ‖u‖)) • u = ‖w‖ • (-((1 / ‖u‖) • u)) := by
            rw [smul_neg, smul_smul, neg_smul, mul_one_div]
        _ = ‖w‖ • w1 := by rw [← hu1def, ← h3]
        _ = w := h4
    have hB : 0 < ‖w1 - u1‖ := by
      rw [norm_pos_iff]
      intro h
      have h3 : w1 = u1 := sub_eq_zero.mp h
      apply hw (‖w‖ / ‖u‖)
      calc (‖w‖ / ‖u‖) • u = ‖w‖ • ((1 / ‖u‖) • u) := by
            rw [smul_smul, mul_one_div]
        _ = ‖w‖ • w1 := by rw [← hu1def, ← h3]
        _ = w := h4
    have keyc := key hball
    have hmax : 2 ≤ max ‖w1 + u1‖ ‖w1 - u1‖ := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, max ‖w1 + u1‖ ‖w1 - u1‖ < s ∧ s < 2 :=
        ⟨(max ‖w1 + u1‖ ‖w1 - u1‖ + 2) / 2, by linarith, by linarith⟩
      have hspos : 0 < s := lt_of_le_of_lt (le_trans (norm_nonneg _) (le_max_left _ _)) hs1
      have h9 : (0 : ℝ) < 1 / s := by positivity
      have ha : ‖(1 / s) • w1 + (1 / s) • u1‖ < 1 := by
        rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos h9, one_div_mul_eq_div,
          div_lt_one hspos]
        exact lt_of_le_of_lt (le_max_left _ _) hs1
      have hb : ‖(1 / s) • w1 - (1 / s) • u1‖ < 1 := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos h9, one_div_mul_eq_div,
          div_lt_one hspos]
        exact lt_of_le_of_lt (le_max_right _ _) hs1
      have h := keyc ((1 / s) • u1) ((1 / s) • w1) ha hb
      rw [norm_smul, norm_smul, hu1, hw1, Real.norm_eq_abs, abs_of_pos h9] at h
      have h10 : 1 / s * 1 + 1 / s * 1 = 2 / s := by ring
      rw [h10, div_lt_one hspos] at h
      linarith
    obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min ‖w1 + u1‖ ‖w1 - u1‖ := ⟨_, rfl⟩
    have hε : 0 < ε := by
      rw [hεdef]
      exact lt_min hA hB
    have hspos : (0 : ℝ) < 2 + ε / 2 := by linarith
    have h9 : (0 : ℝ) < 1 / (2 + ε / 2) := by positivity
    have ha : ‖(1 / (2 + ε / 2)) • (w1 - u1) + (1 / (2 + ε / 2)) • (w1 + u1)‖ < 1 := by
      have h11 : (1 / (2 + ε / 2)) • (w1 - u1) + (1 / (2 + ε / 2)) • (w1 + u1) =
          (1 / (2 + ε / 2)) • ((2 : ℝ) • w1) := by
        rw [← smul_add]
        congr 1
        rw [two_smul]
        abel
      rw [h11, norm_smul, norm_smul, hw1, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h9,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_one, one_div_mul_eq_div, div_lt_one hspos]
      linarith
    have hb : ‖(1 / (2 + ε / 2)) • (w1 - u1) - (1 / (2 + ε / 2)) • (w1 + u1)‖ < 1 := by
      have h11 : (1 / (2 + ε / 2)) • (w1 - u1) - (1 / (2 + ε / 2)) • (w1 + u1) =
          (1 / (2 + ε / 2)) • (-((2 : ℝ) • u1)) := by
        rw [← smul_sub]
        congr 1
        rw [two_smul]
        abel
      rw [h11, norm_smul, norm_neg, norm_smul, hu1, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos h9, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_one, one_div_mul_eq_div,
        div_lt_one hspos]
      linarith
    have h := keyc ((1 / (2 + ε / 2)) • (w1 + u1)) ((1 / (2 + ε / 2)) • (w1 - u1)) ha hb
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos h9, ← mul_add, one_div_mul_eq_div,
      div_lt_one hspos] at h
    have h12 := max_add_min ‖w1 + u1‖ ‖w1 - u1‖
    rw [← hεdef] at h12
    linarith
  · intro hrank x y r s hr hs
    rw [rank_le_one_iff] at hrank
    obtain ⟨e, he⟩ := hrank
    by_cases he0 : e = 0
    · have hall : ∀ p : E, p = 0 := by
        intro p
        obtain ⟨a, ha⟩ := he p
        rw [← ha, he0, smul_zero]
      right
      refine ⟨x, r, hr, ?_⟩
      ext p
      simp only [Set.mem_inter_iff, Metric.mem_ball]
      rw [hall p, hall x, hall y]
      simp [hr, hs]
    · have hc : 0 < ‖e‖ := norm_pos_iff.mpr he0
      obtain ⟨ξ, rfl⟩ := he x
      obtain ⟨η, rfl⟩ := he y
      have mem : ∀ (lam ζ ρ : ℝ), lam • e ∈ Metric.ball (ζ • e) ρ ↔ |lam - ζ| < ρ / ‖e‖ := by
        intro lam ζ ρ
        rw [Metric.mem_ball, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          lt_div_iff₀ hc]
      by_cases hlh : max (ξ - r / ‖e‖) (η - s / ‖e‖) < min (ξ + r / ‖e‖) (η + s / ‖e‖)
      · right
        refine ⟨((max (ξ - r / ‖e‖) (η - s / ‖e‖) + min (ξ + r / ‖e‖) (η + s / ‖e‖)) / 2) • e,
          (min (ξ + r / ‖e‖) (η + s / ‖e‖) - max (ξ - r / ‖e‖) (η - s / ‖e‖)) / 2 * ‖e‖,
          mul_pos (by linarith) hc, ?_⟩
        ext p
        obtain ⟨lam, rfl⟩ := he p
        rw [Set.mem_inter_iff, mem, mem, mem, mul_div_assoc, div_self hc.ne', mul_one, abs_lt,
          abs_lt, abs_lt]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          have hlo : max (ξ - r / ‖e‖) (η - s / ‖e‖) < lam := max_lt (by linarith) (by linarith)
          have hhi : lam < min (ξ + r / ‖e‖) (η + s / ‖e‖) := lt_min (by linarith) (by linarith)
          constructor <;> linarith
        · rintro ⟨h1, h2⟩
          have hlo : max (ξ - r / ‖e‖) (η - s / ‖e‖) < lam := by linarith
          have hhi : lam < min (ξ + r / ‖e‖) (η + s / ‖e‖) := by linarith
          have h5 := max_lt_iff.mp hlo
          have h6 := lt_min_iff.mp hhi
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · left
        ext p
        obtain ⟨lam, rfl⟩ := he p
        rw [Set.mem_inter_iff, mem, mem, abs_lt, abs_lt]
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        apply hlh
        have hlo : max (ξ - r / ‖e‖) (η - s / ‖e‖) < lam := max_lt (by linarith) (by linarith)
        have hhi : lam < min (ξ + r / ‖e‖) (η + s / ‖e‖) := lt_min (by linarith) (by linarith)
        exact lt_trans hlo hhi
