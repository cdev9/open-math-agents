import OMAStatements.S_mo_438057
import Mathlib

namespace OMA.Aux438057

open OMA.S_mo_438057

lemma profile_eq (c r : ℝ) (hc : 0 < c) (hr : 0 ≤ r) :
    profile c r = c / 4 * r - c ^ 2 / 8 + c ^ 3 / 8 * (1 / (c + 2 * r)) := by
  unfold profile
  have h : c + 2 * r ≠ 0 := by positivity
  field_simp
  ring

lemma inv_convex (s₁ s₂ a b : ℝ) (h1 : 0 < s₁) (h2 : 0 < s₂) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : 1 / (a * s₁ + b * s₂) ≤ a * (1 / s₁) + b * (1 / s₂) := by
  have hpos : 0 < a * s₁ + b * s₂ := by
    rcases eq_or_lt_of_le ha with h | h
    · have hb1 : b = 1 := by linarith
      rw [← h, hb1]
      linarith
    · have h3 := mul_pos h h1
      have h4 := mul_nonneg hb h2.le
      linarith
  rw [div_le_iff₀ hpos]
  have e : (a * (1 / s₁) + b * (1 / s₂)) * (a * s₁ + b * s₂)
      = a ^ 2 + b ^ 2 + a * b * (s₁ / s₂ + s₂ / s₁) := by
    have h1' : s₁ ≠ 0 := h1.ne'
    have h2' : s₂ ≠ 0 := h2.ne'
    field_simp
    ring
  rw [e]
  have h3 : 2 ≤ s₁ / s₂ + s₂ / s₁ := by
    rw [div_add_div _ _ h2.ne' h1.ne', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (s₁ - s₂)]
  have h4 : a * b * 2 ≤ a * b * (s₁ / s₂ + s₂ / s₁) :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg ha hb)
  have h5 : a ^ 2 + b ^ 2 + a * b * 2 = 1 := by
    calc a ^ 2 + b ^ 2 + a * b * 2 = (a + b) ^ 2 := by ring
      _ = 1 := by
        rw [hab]
        norm_num
  linarith

lemma profile_mono (c r ρ : ℝ) (hc : 0 < c) (hr : 0 ≤ r) (hrρ : r ≤ ρ) :
    profile c r ≤ profile c ρ := by
  unfold profile
  have hρ : 0 ≤ ρ := hr.trans hrρ
  have hd : 0 ≤ ρ - r := sub_nonneg.mpr hrρ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h_a : 0 ≤ c * (c * ((ρ - r) * (ρ + r))) :=
    mul_nonneg hc.le (mul_nonneg hc.le (mul_nonneg hd (add_nonneg hρ hr)))
  have h_b : 0 ≤ c * (r * ρ * (ρ - r)) := mul_nonneg hc.le (mul_nonneg (mul_nonneg hr hρ) hd)
  nlinarith [h_a, h_b]

lemma profile_convex (c r₁ r₂ a b : ℝ) (hc : 0 < c) (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    profile c (a * r₁ + b * r₂) ≤ a * profile c r₁ + b * profile c r₂ := by
  have hρ : 0 ≤ a * r₁ + b * r₂ := by positivity
  rw [profile_eq c _ hc hρ, profile_eq c _ hc h1, profile_eq c _ hc h2]
  have hinv := inv_convex (c + 2 * r₁) (c + 2 * r₂) a b (by positivity) (by positivity) ha hb hab
  have ec : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  have es : a * (c + 2 * r₁) + b * (c + 2 * r₂) = c + 2 * (a * r₁ + b * r₂) := by
    linarith
  rw [es] at hinv
  have hc3 : 0 ≤ c ^ 3 / 8 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hinv hc3
  have e2 : a * (c ^ 2 / 8) + b * (c ^ 2 / 8) = c ^ 2 / 8 := by rw [← add_mul, hab, one_mul]
  nlinarith [h3, e2]

lemma real_bound (c r v N : ℝ) (hc : 0 < c) (hr : 0 ≤ r) (hN : c * N ≤ r ^ 3)
    (hv : (c / (c + r)) ^ 2 * r ^ 2 / 2 - (c / (c + r)) ^ 3 * N / 6 ≤ (c / (c + r)) * v) :
    profile c r ≤ v := by
  have hs : 0 < c + r := by positivity
  have hc' : c ≠ 0 := hc.ne'
  have hs' : c + r ≠ 0 := hs.ne'
  have h0' : c + 2 * r ≠ 0 := by positivity
  have key : (c / (c + r)) * r ^ 2 / 2 - (c / (c + r)) ^ 2 * (r ^ 3 / c) / 6 - profile c r
      = c * r ^ 2 * (2 * c * r + r ^ 2) / (6 * (c + r) ^ 2 * (c + 2 * r)) := by
    unfold profile
    field_simp
    ring
  have ht0 : 0 < c / (c + r) := div_pos hc hs
  generalize c / (c + r) = t at hv key ht0
  have h1 : t * r ^ 2 / 2 - t ^ 2 * N / 6 ≤ v := by
    have e : t * (t * r ^ 2 / 2 - t ^ 2 * N / 6) = t ^ 2 * r ^ 2 / 2 - t ^ 3 * N / 6 := by ring
    have h0 : t * (t * r ^ 2 / 2 - t ^ 2 * N / 6) ≤ t * v := by
      rw [e]
      exact hv
    exact le_of_mul_le_mul_left h0 ht0
  have hN' : N ≤ r ^ 3 / c := by
    rw [le_div_iff₀ hc]
    linarith
  have h2 : t ^ 2 * N / 6 ≤ t ^ 2 * (r ^ 3 / c) / 6 := by
    have h3 := mul_le_mul_of_nonneg_left hN' (sq_nonneg t)
    linarith
  have hnn : 0 ≤ c * r ^ 2 * (2 * c * r + r ^ 2) / (6 * (c + r) ^ 2 * (c + 2 * r)) := by
    positivity
  linarith

end OMA.Aux438057

theorem OMA.solution : type_of% @OMA.S_mo_438057.main := by
  intro n A c V hc hA hV0 hVconv hVlow
  constructor
  · refine ⟨convex_univ, ?_⟩
    intro y₁ _ y₂ _ a b ha hb hab
    simp only [smul_eq_mul]
    have hnorm : ‖A (a • y₁ + b • y₂)‖ ≤ a * ‖A y₁‖ + b * ‖A y₂‖ := by
      rw [map_add, map_smul, map_smul]
      calc ‖a • A y₁ + b • A y₂‖ ≤ ‖a • A y₁‖ + ‖b • A y₂‖ := norm_add_le _ _
        _ = a * ‖A y₁‖ + b * ‖A y₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact (OMA.Aux438057.profile_mono c _ _ hc (norm_nonneg _) hnorm).trans
      (OMA.Aux438057.profile_convex c _ _ a b hc (norm_nonneg _) (norm_nonneg _) ha hb hab)
  · intro y
    apply OMA.Aux438057.real_bound c ‖A y‖ (V y) (‖y‖ ^ 3) hc (norm_nonneg _) (hA y)
    have hs : 0 < c + ‖A y‖ := by positivity
    have ht0 : 0 ≤ c / (c + ‖A y‖) := (div_pos hc hs).le
    have ht1 : c / (c + ‖A y‖) ≤ 1 := by
      rw [div_le_one hs]
      linarith [norm_nonneg (A y)]
    generalize c / (c + ‖A y‖) = t at ht0 ht1
    have hconv : V (t • y + (1 - t) • (0 : EuclideanSpace ℝ (Fin n)))
        ≤ t • V y + (1 - t) • V 0 :=
      hVconv.2 (Set.mem_univ y) (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n))) ht0
        (sub_nonneg.mpr ht1) (by ring)
    rw [smul_zero, add_zero, hV0, smul_zero, add_zero, smul_eq_mul] at hconv
    have hlow := hVlow (t • y)
    rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht0] at hlow
    have e : (t * ‖A y‖) ^ 2 / 2 - (t * ‖y‖) ^ 3 / 6
        = t ^ 2 * ‖A y‖ ^ 2 / 2 - t ^ 3 * ‖y‖ ^ 3 / 6 := by ring
    rw [e] at hlow
    exact hlow.trans hconv
