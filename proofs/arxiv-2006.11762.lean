import OMAStatements.S_arxiv_2006_11762
import Mathlib

namespace OMA.Aux200611762

theorem real_core (A B q u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hu2 : u ^ 2 = A + B - 2 * q) (hv2 : v ^ 2 = A + B + 2 * q) :
    (q ≠ 0 →
        2 * q / (A + B + u * v) = (A + B - v * u) / (2 * q) ∧
        (2 * q / (A + B + u * v)) ^ 2 - q⁻¹ * (A + B) * (2 * q / (A + B + u * v)) + 1 = 0) ∧
      (-1 < 2 * q / (A + B + u * v) ∧ 2 * q / (A + B + u * v) < 1) ∧
      1 - 2 * q / (A + B + u * v) = 2 * u / (v + u) ∧
      1 + 2 * q / (A + B + u * v) = 2 * v / (v + u) ∧
      ((2 * q / (A + B + u * v) - q) ^ 2 - (1 + q ^ 2 - A - B)) * (u * v + A + B - 2 * q ^ 2) =
        -(2 * u * v) * (1 + q ^ 2 - A - B) ∧
      (u * v + A + B - 2 * q ^ 2 ≠ 0 →
        (2 * q / (A + B + u * v) - q) ^ 2 - (1 + q ^ 2 - A - B) = -(2 * u * v) /
          (u * v + A + B - 2 * q ^ 2) * (1 + q ^ 2 - A - B)) := by
  have hq : q = (v ^ 2 - u ^ 2) / 4 := by linarith
  have hA : A = (u ^ 2 + v ^ 2) / 2 - B := by linarith
  have hden : A + B + u * v = (v + u) ^ 2 / 2 := by rw [hA]; ring
  have hpos : 0 < v + u := by positivity
  have hne : v + u ≠ 0 := hpos.ne'
  have hτ : 2 * q / (A + B + u * v) = (v - u) / (v + u) := by
    rw [hden, hq, div_eq_div_iff (by positivity) hne]
    ring
  rw [hτ]
  have h5 : (((v - u) / (v + u) - q) ^ 2 - (1 + q ^ 2 - A - B)) * (u * v + A + B - 2 * q ^ 2) =
        -(2 * u * v) * (1 + q ^ 2 - A - B) := by
    have e : (v - u) / (v + u) - q = ((v - u) - q * (v + u)) / (v + u) := by
      field_simp
    rw [e, div_pow, hA, hq]
    field_simp
    ring
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, h5, ?_⟩
  · intro hq0
    constructor
    · rw [div_eq_div_iff hne (mul_ne_zero two_ne_zero hq0), hA, hq]
      ring
    · have e : q⁻¹ * (A + B) * ((v - u) / (v + u)) = 2 * (u ^ 2 + v ^ 2) / (v + u) ^ 2 := by
        rw [inv_mul_eq_div, div_mul_div_comm,
          div_eq_div_iff (mul_ne_zero hq0 hne) (pow_ne_zero 2 hne), hA, hq]
        ring
      rw [e]
      field_simp
      ring
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_one hpos]; linarith
  · field_simp; ring
  · field_simp; ring
  · intro hne'
    rw [div_mul_eq_mul_div, eq_div_iff hne']
    exact h5

end OMA.Aux200611762

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11762.main := by
  intro d x y hxy hxy'
  have hu : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hv : 0 < ‖x + y‖ := norm_pos_iff.mpr (fun h => hxy' (eq_neg_of_add_eq_zero_left h))
  have hu2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y := by
    rw [norm_sub_sq_real]; ring
  have hv2 : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * inner ℝ x y := by
    rw [norm_add_sq_real]; ring
  exact OMA.Aux200611762.real_core (‖x‖ ^ 2) (‖y‖ ^ 2) (inner ℝ x y) ‖x - y‖ ‖x + y‖ hu hv hu2 hv2
