import OMAStatements.S_mo_179414
import Mathlib

namespace OMA.Aux179414

open OMA.S_mo_179414 Quaternion

lemma q_re (b c d : ℝ) : (q b c d).re = 0 := rfl
lemma q_imI (b c d : ℝ) : (q b c d).imI = b := rfl
lemma q_imJ (b c d : ℝ) : (q b c d).imJ = c := rfl
lemma q_imK (b c d : ℝ) : (q b c d).imK = d := rfl

lemma phi_re (b c d : ℝ) (z : ℂ) : (φ b c d z).re = z.re := by
  simp [φ, q_re]
lemma phi_imI (b c d : ℝ) (z : ℂ) : (φ b c d z).imI = z.im * b := by
  simp [φ, q_imI]
lemma phi_imJ (b c d : ℝ) (z : ℂ) : (φ b c d z).imJ = z.im * c := by
  simp [φ, q_imJ]
lemma phi_imK (b c d : ℝ) (z : ℂ) : (φ b c d z).imK = z.im * d := by
  simp [φ, q_imK]

end OMA.Aux179414

open OMA.S_mo_179414 OMA.Aux179414 Quaternion in
theorem OMA.solution : type_of% @OMA.S_mo_179414.main := by
  intro b c d h
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      q_re, q_imI, q_imJ, q_imK] <;>
      first | ring1 | linear_combination (-1 : ℝ) * h | linear_combination h
  · intro z w
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, phi_re, phi_imI, phi_imJ, phi_imK, Complex.mul_re, Complex.mul_im] <;>
      first | ring1 | linear_combination (z.im * w.im) * h | linear_combination (-(z.im * w.im)) * h
  · ext <;> simp [phi_re, phi_imI, phi_imJ, phi_imK]
  · intro z hz
    have h1 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]
      norm_num
    rw [Quaternion.normSq_def']
    simp only [phi_re, phi_imI, phi_imJ, phi_imK]
    linear_combination h1 + z.im ^ 2 * h
