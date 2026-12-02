import OMAStatements.S_mo_392819
import Mathlib

open Filter Topology MeasureTheory

namespace OMA.Aux392819

variable {𝕜 : Type} [RCLike 𝕜] {H : Type} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

lemma det (A S B X : H →L[𝕜] H) (b : ℝ) (hA : ‖A‖ ≤ b) (hB : ‖B‖ ≤ b) :
    ‖S - X‖ * (1 - b ^ 2) ≤
      ‖S - X + A * S * ContinuousLinearMap.adjoint A - B * X * ContinuousLinearMap.adjoint B‖ +
        2 * b * ‖S‖ * ‖B - A‖ := by
  have hb0 : 0 ≤ b := le_trans (norm_nonneg A) hA
  have hBs : ‖ContinuousLinearMap.adjoint B‖ = ‖B‖ := LinearIsometryEquiv.norm_map _ B
  have hEs : ‖ContinuousLinearMap.adjoint B - ContinuousLinearMap.adjoint A‖ = ‖B - A‖ := by
    rw [← map_sub]
    exact LinearIsometryEquiv.norm_map _ _
  set Bs := ContinuousLinearMap.adjoint B with hBsdef
  set As := ContinuousLinearMap.adjoint A with hAsdef
  have hid : S - X = (S - X + A * S * As - B * X * Bs) +
      ((B - A) * S * Bs + A * S * (Bs - As)) - B * (S - X) * Bs := by
    noncomm_ring
  have h1 : ‖S - X‖ ≤ ‖S - X + A * S * As - B * X * Bs‖ +
      (‖B - A‖ * ‖S‖ * ‖Bs‖ + ‖A‖ * ‖S‖ * ‖Bs - As‖) + ‖B‖ * ‖S - X‖ * ‖Bs‖ := by
    have e1 : ‖(B - A) * S * Bs‖ ≤ ‖B - A‖ * ‖S‖ * ‖Bs‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have e2 : ‖A * S * (Bs - As)‖ ≤ ‖A‖ * ‖S‖ * ‖Bs - As‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have e3 : ‖B * (S - X) * Bs‖ ≤ ‖B‖ * ‖S - X‖ * ‖Bs‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have e4 := norm_sub_le ((S - X + A * S * As - B * X * Bs) +
      ((B - A) * S * Bs + A * S * (Bs - As))) (B * (S - X) * Bs)
    have e5 := norm_add_le (S - X + A * S * As - B * X * Bs)
      ((B - A) * S * Bs + A * S * (Bs - As))
    have e6 := norm_add_le ((B - A) * S * Bs) (A * S * (Bs - As))
    rw [← hid] at e4
    linarith
  rw [hBs, hEs] at h1
  have t1 : ‖B - A‖ * ‖S‖ * ‖B‖ ≤ ‖B - A‖ * ‖S‖ * b :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have t2 : ‖A‖ * ‖S‖ * ‖B - A‖ ≤ b * ‖S‖ * ‖B - A‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (norm_nonneg S)) (norm_nonneg _)
  have t3 : ‖B‖ * ‖S - X‖ * ‖B‖ ≤ b * ‖S - X‖ * b :=
    mul_le_mul (mul_le_mul_of_nonneg_right hB (norm_nonneg _)) hB (norm_nonneg _) (by positivity)
  nlinarith [t1, t2, t3, h1]

end OMA.Aux392819

theorem OMA.solution : type_of% @OMA.S_mo_392819.main := by
  intro 𝕜 _ H _ _ _ Ω _ μ _ A S Ah St hA h1 h2 ε hε
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = (1 + ‖A‖) / 2 := ⟨_, rfl⟩
  have ha0 : 0 ≤ ‖A‖ := norm_nonneg A
  have hab : ‖A‖ < b := by rw [hbdef]; linarith
  have hb1 : b < 1 := by rw [hbdef]; linarith
  have hb0 : 0 < b := by linarith
  have hc : 0 < 1 - b ^ 2 := by nlinarith
  have hη : 0 < b - ‖A‖ := by linarith
  have hS0 : 0 ≤ ‖S‖ := norm_nonneg S
  have hS1 : 0 < ‖S‖ + 1 := by linarith
  have hε1 : 0 < ε * (1 - b ^ 2) / 2 := by positivity
  have hε2 : 0 < ε * (1 - b ^ 2) / (4 * (‖S‖ + 1)) := by positivity
  have hsub : ∀ T : ℕ, {ω | ε ≤ ‖S - St T ω‖} ⊆
      ({ω | b - ‖A‖ ≤ ‖Ah T ω - A‖} ∪
        {ω | ε * (1 - b ^ 2) / 2 ≤ ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A
          - Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖}) ∪
        {ω | ε * (1 - b ^ 2) / (4 * (‖S‖ + 1)) ≤ ‖Ah T ω - A‖} := by
    intro T ω hω
    by_contra hcon
    have hω' : ε ≤ ‖S - St T ω‖ := hω
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at hcon
    obtain ⟨⟨hE1, hR⟩, hE2⟩ := hcon
    have hE1' : ‖Ah T ω - A‖ < b - ‖A‖ := lt_of_not_ge hE1
    have hR' : ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A
          - Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖ < ε * (1 - b ^ 2) / 2 :=
      lt_of_not_ge hR
    have hE2' : ‖Ah T ω - A‖ < ε * (1 - b ^ 2) / (4 * (‖S‖ + 1)) := lt_of_not_ge hE2
    have hB : ‖Ah T ω‖ ≤ b := by
      have h3 : ‖Ah T ω‖ ≤ ‖A‖ + ‖Ah T ω - A‖ := by
        calc ‖Ah T ω‖ = ‖A + (Ah T ω - A)‖ := by rw [add_sub_cancel]
          _ ≤ ‖A‖ + ‖Ah T ω - A‖ := norm_add_le _ _
      linarith
    have hdet := OMA.Aux392819.det A S (Ah T ω) (St T ω) b hab.le hB
    have hk : 2 * b * ‖S‖ * ‖Ah T ω - A‖ ≤ ε * (1 - b ^ 2) / 2 := by
      have hk1 : 2 * b * ‖S‖ * ‖Ah T ω - A‖ ≤
          2 * 1 * (‖S‖ + 1) * (ε * (1 - b ^ 2) / (4 * (‖S‖ + 1))) := by
        apply mul_le_mul _ hE2'.le (norm_nonneg _) (by positivity)
        apply mul_le_mul _ (by linarith) (norm_nonneg _) (by positivity)
        linarith
      have hk2 : 2 * 1 * (‖S‖ + 1) * (ε * (1 - b ^ 2) / (4 * (‖S‖ + 1))) =
          ε * (1 - b ^ 2) / 2 := by
        field_simp
        ring
      linarith
    have h4 : ε * (1 - b ^ 2) ≤ ‖S - St T ω‖ * (1 - b ^ 2) :=
      mul_le_mul_of_nonneg_right hω' hc.le
    linarith
  have hbound : ∀ T : ℕ, μ {ω | ε ≤ ‖S - St T ω‖} ≤
      μ {ω | b - ‖A‖ ≤ ‖Ah T ω - A‖} +
        μ {ω | ε * (1 - b ^ 2) / 2 ≤ ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A
          - Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖} +
        μ {ω | ε * (1 - b ^ 2) / (4 * (‖S‖ + 1)) ≤ ‖Ah T ω - A‖} := fun T =>
    (measure_mono (hsub T)).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  have hsum := ((h1 _ hη).add (h2 _ hε1)).add (h1 _ hε2)
  simp only [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun T => zero_le) hbound
