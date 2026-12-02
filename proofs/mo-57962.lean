import OMAStatements.S_mo_57962
import Mathlib

namespace OMA.Aux57962

lemma uniq (x y s : ℝ) (hx : 0 < x) (hy : 0 < y) (hs : s = y / x) (hxy : x + y = 1 / 2) :
    x = 1 / (2 * (1 + s)) := by
  subst hs
  have h1 : 2 * (1 + y / x) ≠ 0 := by positivity
  rw [eq_div_iff h1]
  have h2 : x * (2 * (1 + y / x)) = 2 * (x + y) := by
    field_simp
  rw [h2]
  linarith

lemma ratio (x y a b c d : ℝ) (hx : 0 < x) (ha : 0 < a) (hd : 0 < d)
    (hprod : x * x * (b * c) = y * y * (a * d)) : b * c / (d * a) = (y / x) ^ 2 := by
  rw [div_pow, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination hprod

end OMA.Aux57962

theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by
  intro a b c d ha hb hc hd
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  have hc' : c ≠ 0 := hc.ne'
  have hd' : d ≠ 0 := hd.ne'
  constructor
  · have hpos : 0 < b * c / (d * a) := by positivity
    have hs0 : 0 < Real.sqrt (b * c / (d * a)) := Real.sqrt_pos.mpr hpos
    have hs2 : Real.sqrt (b * c / (d * a)) ^ 2 * (d * a) = b * c := by
      rw [Real.sq_sqrt hpos.le]
      field_simp
    generalize Real.sqrt (b * c / (d * a)) = s at hs0 hs2
    have h1s : (1 + s) ≠ 0 := by positivity
    have hX0 : 0 < 1 / (2 * (1 + s)) := by positivity
    have hXs : 1 / (2 * (1 + s)) + s * (1 / (2 * (1 + s))) = 1 / 2 := by
      field_simp
    generalize 1 / (2 * (1 + s)) = X at hX0 hXs
    refine ⟨1, s * a / c, X / a, s * X / b, one_pos, by positivity, by positivity,
      by positivity, ?_⟩
    unfold OMA.S_mo_57962.Balanced
    have e1 : 1 * (X / a) * a = X := by field_simp
    have e2 : 1 * (s * X / b) * b = s * X := by field_simp
    have e3 : s * a / c * (X / a) * c = s * X := by field_simp
    have e4 : s * a / c * (s * X / b) * d = X := by
      have h : s * a / c * (s * X / b) * d = (s ^ 2 * (d * a)) * X / (b * c) := by
        field_simp
      rw [h, hs2, mul_div_cancel_left₀ _ (by positivity)]
    rw [e1, e2, e3, e4]
    exact ⟨hXs, by linarith, hXs, by linarith⟩
  · intro l m α β hl hm hα hβ hB
    obtain ⟨h1, h2, h3, h4⟩ := hB
    have hx : 0 < l * α * a := by positivity
    have hy : 0 < l * β * b := by positivity
    have hyz : l * β * b = m * α * c := by linarith
    have hxw : l * α * a = m * β * d := by linarith
    refine ⟨?_, hyz, hxw⟩
    have hprod : (l * α * a) * (m * β * d) * (b * c) = (l * β * b) * (m * α * c) * (a * d) := by
      ring
    rw [← hxw, ← hyz] at hprod
    have hratio := OMA.Aux57962.ratio (l * α * a) (l * β * b) a b c d hx ha hd hprod
    apply OMA.Aux57962.uniq (l * α * a) (l * β * b) _ hx hy _ h1
    rw [hratio, Real.sqrt_sq (by positivity)]
