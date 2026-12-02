import OMAStatements.S_mo_472713
import Mathlib

open Polynomial

namespace OMA.Aux472713

variable {K : Type} [Field K]

noncomputable def quad (b c : K) : K[X] := C 1 * X ^ 2 + C b * X + C c

lemma quad_cube (b c : K) : (quad b c) ^ 3 = X ^ 6 + C (3 * b) * X ^ 5
    + C (3 * b ^ 2 + 3 * c) * X ^ 4 + C (b ^ 3 + 6 * b * c) * X ^ 3
    + C (3 * b ^ 2 * c + 3 * c ^ 2) * X ^ 2 + C (3 * b * c ^ 2) * X + C (c ^ 3) := by
  unfold quad
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one]
  ring

lemma quad_cube_coeff5 (b c : K) : ((quad b c) ^ 3).coeff 5 = 3 * b := by
  rw [quad_cube]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

lemma quad_cube_coeff4 (b c : K) : ((quad b c) ^ 3).coeff 4 = 3 * b ^ 2 + 3 * c := by
  rw [quad_cube]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

lemma quad_natDegree (b c : K) : (quad b c).natDegree = 2 :=
  natDegree_quadratic one_ne_zero

lemma quad_monic (b c : K) : (quad b c).Monic :=
  leadingCoeff_quadratic one_ne_zero

lemma eq_quad (g : K[X]) (hgm : g.Monic) (hgd : g.natDegree = 2) :
    g = quad (g.coeff 1) (g.coeff 0) := by
  have h2 : g.coeff 2 = 1 := by
    have h0 := hgm.coeff_natDegree
    rw [hgd] at h0
    exact h0
  ext n
  unfold quad
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp [h2]
  · have h0 : g.coeff (n + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h0]

lemma key (p : K[X]) (hp : p.Monic) (hdeg : p.natDegree = 6) (b' c' : K) :
    ((p - (quad b' c') ^ 3).natDegree ≤ 3 ↔
      (p.coeff 5 = 3 * b' ∧ p.coeff 4 = 3 * b' ^ 2 + 3 * c')) := by
  rw [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h
    have h5 := h 5 (by norm_num)
    have h4 := h 4 (by norm_num)
    rw [coeff_sub, quad_cube_coeff5, sub_eq_zero] at h5
    rw [coeff_sub, quad_cube_coeff4, sub_eq_zero] at h4
    exact ⟨h5, h4⟩
  · rintro ⟨h5, h4⟩ N hN
    rw [coeff_sub]
    have hq_monic : (quad b' c').Monic := quad_monic b' c'
    have hq3_monic : ((quad b' c') ^ 3).Monic := hq_monic.pow 3
    have hq3_deg : ((quad b' c') ^ 3).natDegree = 6 := by
      simp [hq_monic.natDegree_pow, quad_natDegree]
    rcases Nat.lt_or_ge 6 N with h6 | h6
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
        sub_zero]
    · have hcases : N = 4 ∨ N = 5 ∨ N = 6 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [quad_cube_coeff4, h4, sub_self]
      · rw [quad_cube_coeff5, h5, sub_self]
      · have e1 : p.coeff 6 = 1 := by
          have h0 := hp.coeff_natDegree
          rw [hdeg] at h0
          exact h0
        have e2 : ((quad b' c') ^ 3).coeff 6 = 1 := by
          have h0 := hq3_monic.coeff_natDegree
          rw [hq3_deg] at h0
          exact h0
        rw [e1, e2, sub_self]

end OMA.Aux472713

theorem OMA.solution : type_of% @OMA.S_mo_472713.main := by
  intro K _ _ p hp hdeg
  have h3 : (3 : K) ≠ 0 := by norm_num
  refine ⟨OMA.Aux472713.quad (p.coeff 5 / 3) ((p.coeff 4 - 3 * (p.coeff 5 / 3) ^ 2) / 3),
    ⟨OMA.Aux472713.quad_monic _ _, OMA.Aux472713.quad_natDegree _ _, ?_⟩, ?_⟩
  · rw [OMA.Aux472713.key p hp hdeg]
    constructor
    · rw [← mul_div_assoc, mul_div_cancel_left₀ _ h3]
    · have e : 3 * ((p.coeff 4 - 3 * (p.coeff 5 / 3) ^ 2) / 3)
          = p.coeff 4 - 3 * (p.coeff 5 / 3) ^ 2 := by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ h3]
      rw [e]
      ring
  · rintro g ⟨hgm, hgd, hg3⟩
    have hgq := OMA.Aux472713.eq_quad g hgm hgd
    rw [hgq] at hg3
    rw [OMA.Aux472713.key p hp hdeg] at hg3
    obtain ⟨h5, h4⟩ := hg3
    have hb' : g.coeff 1 = p.coeff 5 / 3 := by
      rw [h5, mul_div_cancel_left₀ _ h3]
    have hc' : g.coeff 0 = (p.coeff 4 - 3 * (p.coeff 5 / 3) ^ 2) / 3 := by
      rw [h4, ← hb']
      have e : 3 * g.coeff 1 ^ 2 + 3 * g.coeff 0 - 3 * g.coeff 1 ^ 2 = 3 * g.coeff 0 := by ring
      rw [e, mul_div_cancel_left₀ _ h3]
    rw [hgq, hb', hc']
