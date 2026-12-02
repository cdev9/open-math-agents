import OMAStatements.S_mo_293474
import Mathlib

namespace OMA.Aux293474

open OMA.S_mo_293474 Finset

variable {G H : Type} [Fintype G] [Fintype H] [DecidableEq H]

lemma push_sub (F : G → H) (d l : G → ℝ) (h : H) :
    push F d h = push F l h + push F (fun g => d g - l g) h := by
  unfold push
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun g _ => by ring)

lemma push_empty (F : G → H) (r : G → ℝ) (h : H) (hc : ((fiber F h).card : ℝ) = 0) :
    push F r h = 0 := by
  unfold push
  have h0 : fiber F h = ∅ := by
    rw [← Finset.card_eq_zero]
    exact_mod_cast hc
  rw [h0, Finset.sum_empty]

lemma card_sum (F : G → H) : ∑ h, ((fiber F h).card : ℝ) = (Fintype.card G : ℝ) := by
  rw [← Nat.cast_sum]
  congr 1
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := F) (s := Finset.univ) (t := Finset.univ)
    (fun x _ => Finset.mem_univ _)).symm

lemma L2 (F : G → H) (r : G → ℝ) : energy F r ≤ ∑ g, r g ^ 2 := by
  unfold energy
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := F) (f := fun g => r g ^ 2)]
  apply Finset.sum_le_sum
  intro h _
  show (push F r h) ^ 2 / ((fiber F h).card : ℝ) ≤ ∑ g ∈ fiber F h, r g ^ 2
  have hcs : (∑ g ∈ fiber F h, r g) ^ 2 ≤
      ((fiber F h).card : ℝ) * ∑ g ∈ fiber F h, r g ^ 2 := sq_sum_le_card_mul_sum_sq
  have hnn : 0 ≤ ∑ g ∈ fiber F h, r g ^ 2 := Finset.sum_nonneg (fun g _ => sq_nonneg _)
  rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) (fiber F h).card) with hc | hc
  · rw [← hc, div_zero]
    exact hnn
  · rw [div_le_iff₀ hc]
    unfold push
    linarith [hcs]

lemma L1 (F : G → H) (d l : G → ℝ) :
    observed F d ≤ observed F l +
      Real.sqrt ((Fintype.card G : ℝ) * energy F (fun g => d g - l g)) := by
  have h1 : observed F d ≤ observed F l + ∑ h, |push F (fun g => d g - l g) h| := by
    unfold observed
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h _
    rw [push_sub F d l h]
    exact abs_le.mpr
      ⟨by linarith [neg_abs_le (push F l h), neg_abs_le (push F (fun g => d g - l g) h)],
       by linarith [le_abs_self (push F l h), le_abs_self (push F (fun g => d g - l g) h)]⟩
  have h2 : (∑ h, |push F (fun g => d g - l g) h|) ^ 2 ≤
      (Fintype.card G : ℝ) * energy F (fun g => d g - l g) := by
    rw [← card_sum F]
    unfold energy
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · intro h _
      exact Nat.cast_nonneg _
    · intro h _
      exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    · intro h _
      rw [sq_abs]
      by_cases hc : ((fiber F h).card : ℝ) = 0
      · rw [push_empty F _ h hc, hc]
        simp
      · field_simp
  have h3 : 0 ≤ ∑ h, |push F (fun g => d g - l g) h| :=
    Finset.sum_nonneg (fun h _ => abs_nonneg _)
  have h4 : ∑ h, |push F (fun g => d g - l g) h| ≤
      Real.sqrt ((Fintype.card G : ℝ) * energy F (fun g => d g - l g)) := by
    calc ∑ h, |push F (fun g => d g - l g) h|
        = Real.sqrt ((∑ h, |push F (fun g => d g - l g) h|) ^ 2) := (Real.sqrt_sq h3).symm
      _ ≤ Real.sqrt ((Fintype.card G : ℝ) * energy F (fun g => d g - l g)) :=
        Real.sqrt_le_sqrt h2
  linarith

lemma L3 (F : G → H) (r : G → ℝ) (I : Type) [Fintype I] (a : I → ℝ) (φ : I → G → ℝ)
    (hr : ∀ g, r g = ∑ i, a i * φ i g) :
    energy F r = ∑ i, ∑ j, a i * a j * gram F φ i j := by
  have hp : ∀ h, push F r h = ∑ i, a i * push F (φ i) h := by
    intro h
    unfold push
    simp only [hr]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
  unfold energy gram
  have step : ∀ h, (push F r h) ^ 2 / ((fiber F h).card : ℝ) =
      ∑ i, ∑ j, a i * a j *
        (push F (φ i) h * push F (φ j) h / ((fiber F h).card : ℝ)) := by
    intro h
    rw [hp h, pow_two, Finset.sum_mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [step]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]

end OMA.Aux293474

theorem OMA.solution : type_of% @OMA.S_mo_293474.main := by
  intro G H _ _ _ _ _ Q F c k _ _ _ _ l d r
  exact ⟨OMA.Aux293474.L1 F d l, OMA.Aux293474.L2 F r,
    fun I _ a φ hr => OMA.Aux293474.L3 F r I a φ hr⟩
