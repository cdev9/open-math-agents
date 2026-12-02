import OMAStatements.S_arxiv_2111_11903
import Mathlib

open PowerSeries

namespace OMA.Aux211111903

lemma coeff_zero_pow (k : ℕ) : PowerSeries.coeff 0 (catalanSeries ^ k) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, catalanSeries_constantCoeff, one_pow]

lemma coeff_rec (k m : ℕ) :
    PowerSeries.coeff (m + 1) (catalanSeries ^ (k + 1))
      = PowerSeries.coeff (m + 1) (catalanSeries ^ k)
        + PowerSeries.coeff m (catalanSeries ^ (k + 2)) := by
  have h : catalanSeries ^ (k + 1) = catalanSeries ^ k + catalanSeries ^ (k + 2) * X := by
    calc catalanSeries ^ (k + 1) = catalanSeries ^ k * catalanSeries := pow_succ _ _
      _ = catalanSeries ^ k * (catalanSeries ^ 2 * X + 1) := by
          rw [catalanSeries_sq_mul_X_add_one]
      _ = catalanSeries ^ k + catalanSeries ^ (k + 2) * X := by ring
  rw [h, map_add, PowerSeries.coeff_succ_mul_X]

lemma key : ∀ m k : ℕ,
    ((2 * m + k : ℕ) : ℤ) * ((PowerSeries.coeff m (catalanSeries ^ k) : ℕ) : ℤ)
      = (k : ℤ) * (((2 * m + k).choose m : ℕ) : ℤ) := by
  intro m
  induction m with
  | zero =>
    intro k
    rw [coeff_zero_pow]
    simp
  | succ m ihm =>
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      have ih2 := ihm (k + 2)
      rw [coeff_rec]
      have hN1 : 2 * (m + 1) + k = 2 * m + (k + 2) := by ring
      have hN2 : 2 * (m + 1) + (k + 1) = 2 * m + (k + 2) + 1 := by ring
      rw [hN1] at ihk
      rw [hN2]
      have hch := Nat.choose_succ_succ (2 * m + (k + 2)) m
      have hrel := Nat.choose_succ_right_eq (2 * m + (k + 2)) m
      have hsub : 2 * m + (k + 2) - m = m + k + 2 := by omega
      rw [hsub] at hrel
      rw [hch]
      have hrelZ : (((2 * m + (k + 2)).choose (m + 1) : ℕ) : ℤ) * ((m : ℤ) + 1)
          = (((2 * m + (k + 2)).choose m : ℕ) : ℤ) * ((m : ℤ) + (k : ℤ) + 2) := by
        exact_mod_cast hrel
      push_cast
      push_cast at ihk ih2
      have hNpos : (2 * (m : ℤ) + ((k : ℤ) + 2)) ≠ 0 := by positivity
      apply mul_left_cancel₀ hNpos
      linear_combination (2 * (m : ℤ) + ((k : ℤ) + 2) + 1) * ihk
        + (2 * (m : ℤ) + ((k : ℤ) + 2) + 1) * ih2 - 2 * hrelZ

end OMA.Aux211111903

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11903.main := by
  intro n l hl
  have h := OMA.Aux211111903.key (n - l) (2 * l)
  have e : 2 * (n - l) + 2 * l = 2 * n := by omega
  rw [e] at h
  exact_mod_cast h
