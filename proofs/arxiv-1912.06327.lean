import OMAStatements.S_arxiv_1912_06327
import Mathlib

namespace OMA.Aux191206327

open OMA.S_arxiv_1912_06327

lemma mem_H_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin n) → ℝ) :
    P ∈ H f x ↔ ((∃ (a : ℝ) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ), ∀ y, P y = a + L y) ∧
      P x = f x) := Iff.rfl

lemma mem_G_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin n) → ℝ) :
    P ∈ G f x ↔ (P ∈ H f x ∧
      ∃ F : EuclideanSpace ℝ (Fin n) → ℝ, (ContDiff ℝ 1 F ∧ (∃ C : ℝ, ∀ y, |F y| ≤ C) ∧
        (∃ C : ℝ, ∀ y, ‖fderiv ℝ F y‖ ≤ C) ∧ ∀ y, 0 ≤ F y) ∧ jet1 F x = P) := Iff.rfl

lemma exists_F {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (P : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℝ) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hPL : ∀ y, P y = a + L y) (hpos : 0 < P x) :
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ, (ContDiff ℝ 1 F ∧ (∃ C : ℝ, ∀ y, |F y| ≤ C) ∧
      (∃ C : ℝ, ∀ y, ‖fderiv ℝ F y‖ ≤ C) ∧ ∀ y, 0 ≤ F y) ∧ jet1 F x = P := by
  have hPfun : P = fun y => a + L y := funext hPL
  have hPc : ContDiff ℝ 1 P := by
    rw [hPfun]
    exact contDiff_const.add L.contDiff
  have hPd : HasFDerivAt P L x := by
    rw [hPfun]
    exact L.hasFDerivAt.const_add a
  have hL1 : 0 < ‖L‖ + 1 := by positivity
  have hδpos : 0 < P x / (‖L‖ + 1) := div_pos hpos hL1
  have hLδ : ‖L‖ * (P x / (‖L‖ + 1)) ≤ P x := by
    rw [mul_div_assoc', div_le_iff₀ hL1]
    nlinarith [norm_nonneg L]
  let φ : ContDiffBump x :=
    ⟨P x / (‖L‖ + 1) / 2, P x / (‖L‖ + 1), by positivity, by linarith⟩
  have hφc : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.contDiff
  have hFc : ContDiff ℝ 1 (fun y => φ y * P y) := hφc.mul hPc
  have hcs : HasCompactSupport (fun y => φ y * P y) := φ.hasCompactSupport.mul_right
  have hnn : ∀ y, 0 ≤ φ y * P y := by
    intro y
    by_cases hy : dist y x < P x / (‖L‖ + 1)
    · apply mul_nonneg φ.nonneg
      have h1 : P y = P x + L (y - x) := by
        rw [hPL, hPL, map_sub]
        ring
      have h2 : |L (y - x)| ≤ ‖L‖ * (P x / (‖L‖ + 1)) := by
        calc |L (y - x)| = ‖L (y - x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖L‖ * ‖y - x‖ := L.le_opNorm _
          _ ≤ ‖L‖ * (P x / (‖L‖ + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
            rw [← dist_eq_norm]
            exact hy.le
      have h3 := abs_le.mp h2
      linarith [h3.1]
    · have h0 : φ y = 0 := φ.zero_of_le_dist (not_lt.mp hy)
      rw [h0, zero_mul]
  have hb1 : ∃ C : ℝ, ∀ y, |φ y * P y| ≤ C := by
    obtain ⟨C, hC⟩ := hFc.continuous.bounded_above_of_compact_support hcs
    exact ⟨C, fun y => by
      rw [← Real.norm_eq_abs]
      exact hC y⟩
  have hb2 : ∃ C : ℝ, ∀ y, ‖fderiv ℝ (fun y => φ y * P y) y‖ ≤ C :=
    (hFc.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hcs.fderiv ℝ)
  have hev : (fun y => φ y * P y) =ᶠ[nhds x] P := by
    filter_upwards [φ.eventuallyEq_one] with y hy
    rw [hy]
    simp
  have hFx : φ x * P x = P x := hev.eq_of_nhds
  refine ⟨fun y => φ y * P y, ⟨hFc, hb1, hb2, hnn⟩, ?_⟩
  funext y
  show φ x * P x + fderiv ℝ (fun y => φ y * P y) x (y - x) = P y
  rw [hev.fderiv_eq, hPd.fderiv, hFx, hPL x, hPL y, map_sub]
  ring

end OMA.Aux191206327

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06327.main := by
  intro n E f _ _ x _
  constructor
  · intro hpos
    ext P
    constructor
    · intro hP
      exact ((OMA.Aux191206327.mem_G_iff f x P).mp hP).1
    · intro hP
      obtain ⟨⟨a, L, hPL⟩, hPx⟩ := (OMA.Aux191206327.mem_H_iff f x P).mp hP
      rw [OMA.Aux191206327.mem_G_iff]
      refine ⟨hP, ?_⟩
      exact OMA.Aux191206327.exists_F x P a L hPL (by rw [hPx]; exact hpos)
  · intro hzero
    ext P
    rw [Set.mem_singleton_iff]
    constructor
    · intro hP
      obtain ⟨hPH, F, ⟨hF1, _, _, hF0⟩, hjet⟩ := (OMA.Aux191206327.mem_G_iff f x P).mp hP
      have hPx : P x = f x := ((OMA.Aux191206327.mem_H_iff f x P).mp hPH).2
      have hFx : F x = 0 := by
        have h0 := congrFun hjet x
        simp [OMA.S_arxiv_1912_06327.jet1] at h0
        rw [h0, hPx, hzero]
      have hmin : IsLocalMin F x := Filter.Eventually.of_forall (fun y => by
        rw [hFx]
        exact hF0 y)
      have hd : fderiv ℝ F x = 0 := hmin.fderiv_eq_zero
      rw [← hjet]
      funext y
      simp [OMA.S_arxiv_1912_06327.jet1, hFx, hd]
    · intro hP
      rw [hP, OMA.Aux191206327.mem_G_iff]
      refine ⟨(OMA.Aux191206327.mem_H_iff f x 0).mpr ⟨⟨0, 0, fun y => by simp⟩, by simp [hzero]⟩,
        fun _ => (0 : ℝ), ⟨contDiff_const, ⟨0, fun y => by simp⟩, ⟨0, fun y => by simp⟩,
          fun y => le_rfl⟩, ?_⟩
      funext y
      simp [OMA.S_arxiv_1912_06327.jet1]
