import OMAStatements.S_mo_386490
import Mathlib

open MeasureTheory

namespace OMA.Aux386490

noncomputable def f (x : ℝ) : ℝ := max 0 (min x (1 / 2))

lemma f_cont : Continuous f := continuous_const.max (continuous_id.min continuous_const)

lemma f_nonneg (x : ℝ) : 0 ≤ f x := le_max_left _ _

lemma f_le (x : ℝ) : f x ≤ 1 / 2 := max_le (by norm_num) (min_le_right _ _)

lemma f_lip (x y : ℝ) : |f x - f y| ≤ |x - y| := by
  unfold f
  rw [abs_le]
  have h1 := le_abs_self (x - y)
  have h2 := neg_abs_le (x - y)
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

lemma f_half : f (1 / 2) = 1 / 2 := by
  unfold f
  rw [min_self, max_eq_right (by norm_num)]

lemma f_zero : f 0 = 0 := by
  unfold f
  rw [min_eq_left (by norm_num), max_self]

lemma f_holder (p : ℝ) (hp : 1 < p) (x y : ℝ) : |f x - f y| ≤ dist x y ^ (1 / p) := by
  rw [Real.dist_eq]
  have hp0 : 0 < p := by linarith
  have h1p : 1 / p ≤ 1 := by
    rw [div_le_one hp0]
    linarith
  have h1p0 : 0 ≤ 1 / p := by
    apply div_nonneg <;> linarith
  rcases le_or_gt |x - y| 1 with h | h
  · calc |f x - f y| ≤ |x - y| := f_lip x y
      _ = |x - y| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ |x - y| ^ (1 / p) := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h h1p0 h1p
  · have h2 : |f x - f y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [f_nonneg x, f_nonneg y, f_le x, f_le y]
    exact h2.trans (Real.one_le_rpow h.le h1p0)

lemma f_int (a : ℝ) : Integrable f (Measure.dirac a) :=
  Integrable.of_bound f_cont.aestronglyMeasurable (1 / 2)
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (f_nonneg x)]
      exact f_le x))

end OMA.Aux386490

theorem OMA.solution : type_of% @OMA.S_mo_386490.main := by
  intro p hp
  refine ⟨Measure.dirac (1 / 2), Measure.dirac 0, OMA.Aux386490.f, inferInstance, inferInstance,
    OMA.Aux386490.f_holder p hp, OMA.Aux386490.f_int _, OMA.Aux386490.f_int _, ?_⟩
  rw [integral_dirac, integral_dirac, OMA.Aux386490.f_half, OMA.Aux386490.f_zero, sub_zero]
  have hγ1 : (Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))).map Prod.fst = Measure.dirac (1 / 2 : ℝ) :=
    Measure.map_dirac' measurable_fst _
  have hγ2 : (Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))).map Prod.snd = Measure.dirac (0 : ℝ) :=
    Measure.map_dirac' measurable_snd _
  have hle : OMA.S_mo_386490.WpPow p (Measure.dirac (1 / 2)) (Measure.dirac 0)
      ≤ ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂(Measure.dirac ((1 / 2 : ℝ), (0 : ℝ))) := by
    unfold OMA.S_mo_386490.WpPow
    exact iInf_le_of_le _ (iInf_le_of_le ⟨hγ1, hγ2⟩ le_rfl)
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_dirac, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  have hd : dist (1 / 2 : ℝ) 0 = 1 / 2 := by
    rw [Real.dist_eq]
    norm_num
  show dist (1 / 2 : ℝ) 0 ^ p < 1 / 2
  rw [hd]
  calc (1 / 2 : ℝ) ^ p < (1 / 2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hp
    _ = 1 / 2 := Real.rpow_one _
