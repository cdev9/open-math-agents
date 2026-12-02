import OMAStatements.S_mo_428094
import Mathlib

namespace OMA.Aux428094

open OMA.S_mo_428094

variable {k : Type} [Field k] {n : ℕ} [NeZero n]

lemma X_apply (q ζ : k) (v : ZMod n → k) (i : ZMod n) :
    (X (n := n) q ζ) v i = ζ * q ^ i.val * v i := rfl

lemma Y_apply (ξ : k) (v : ZMod n → k) (i : ZMod n) :
    (Y (n := n) ξ) v i = ξ * v (i - 1) := rfl

lemma qkey (q : k) (hqn : q ^ n = 1) (i : ZMod n) : q ^ i.val = q * q ^ (i - 1).val := by
  have e : i = (i - 1) + 1 := by ring
  conv_lhs => rw [e]
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hqn, pow_add, ZMod.val_one_eq_one_mod,
    ← pow_eq_pow_mod _ hqn, pow_one, mul_comm]

lemma stepA (q ζ : k) (W : Submodule k (ZMod n → k)) (hX : ∀ v ∈ W, X q ζ v ∈ W)
    (v : ZMod n → k) (hv : v ∈ W) (s : Finset (ZMod n)) :
    (fun i : ZMod n => (∏ j ∈ s, (ζ * q ^ i.val - ζ * q ^ j.val)) * v i) ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : (fun i : ZMod n => (∏ j ∈ (∅ : Finset (ZMod n)), (ζ * q ^ i.val - ζ * q ^ j.val)) * v i)
        = v := by
      funext i
      simp
    rw [e]
    exact hv
  | insert j s hj ih =>
    have e : (fun i : ZMod n => (∏ j' ∈ insert j s, (ζ * q ^ i.val - ζ * q ^ j'.val)) * v i)
        = X q ζ (fun i : ZMod n => (∏ j' ∈ s, (ζ * q ^ i.val - ζ * q ^ j'.val)) * v i)
          - (ζ * q ^ j.val) •
            (fun i : ZMod n => (∏ j' ∈ s, (ζ * q ^ i.val - ζ * q ^ j'.val)) * v i) := by
      funext i
      rw [Pi.sub_apply, X_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_insert hj]
      ring
    rw [e]
    exact W.sub_mem (hX _ ih) (W.smul_mem _ ih)

end OMA.Aux428094

open OMA.S_mo_428094 OMA.Aux428094 in
theorem OMA.solution : type_of% @OMA.S_mo_428094.main := by
  intro k _ _ n _ q ζ ξ hq hζ hξ
  classical
  have hqn : q ^ n = 1 := hq.pow_eq_one
  constructor
  · apply LinearMap.ext
    intro v
    funext i
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, Pi.smul_apply,
      X_apply, Y_apply, Y_apply, X_apply, smul_eq_mul, qkey q hqn i]
    ring
  · intro W hX hY
    by_cases hW : W = ⊥
    · left
      exact hW
    · right
      obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hW
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
      have hlam : ∀ i j : ZMod n, i ≠ j → ζ * q ^ i.val - ζ * q ^ j.val ≠ 0 := by
        intro i j hij h
        apply hij
        have h1 : q ^ i.val = q ^ j.val := mul_left_cancel₀ hζ (sub_eq_zero.mp h)
        exact ZMod.val_injective n (hq.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h1)
      have hu := stepA q ζ W hX v hvW (Finset.univ.erase i₀)
      have hc : (∏ j ∈ Finset.univ.erase i₀, (ζ * q ^ i₀.val - ζ * q ^ j.val)) * v i₀ ≠ 0 := by
        apply mul_ne_zero _ hi₀
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        exact hlam i₀ j (Finset.ne_of_mem_erase hj).symm
      have hsingle0 : (Pi.single i₀ (1 : k) : ZMod n → k) ∈ W := by
        have e : (Pi.single i₀ (1 : k) : ZMod n → k)
            = ((∏ j ∈ Finset.univ.erase i₀, (ζ * q ^ i₀.val - ζ * q ^ j.val)) * v i₀)⁻¹ •
              (fun i : ZMod n =>
                (∏ j ∈ Finset.univ.erase i₀, (ζ * q ^ i.val - ζ * q ^ j.val)) * v i) := by
          funext i
          rw [Pi.smul_apply, smul_eq_mul]
          by_cases hi : i = i₀
          · subst hi
            rw [Pi.single_eq_same, inv_mul_cancel₀ hc]
          · have hz : ∏ j ∈ Finset.univ.erase i₀, (ζ * q ^ i.val - ζ * q ^ j.val) = 0 :=
              Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) (sub_self _)
            rw [Pi.single_eq_of_ne hi, hz, zero_mul, mul_zero]
        rw [e]
        exact W.smul_mem _ hu
      have hstep : ∀ i : ZMod n, (Pi.single i (1 : k) : ZMod n → k) ∈ W →
          (Pi.single (i + 1) (1 : k) : ZMod n → k) ∈ W := by
        intro i hi
        have e : (Pi.single (i + 1) (1 : k) : ZMod n → k)
            = ξ⁻¹ • Y ξ (Pi.single i (1 : k) : ZMod n → k) := by
          funext j
          rw [Pi.smul_apply, Y_apply, smul_eq_mul]
          by_cases hj : j = i + 1
          · subst hj
            rw [Pi.single_eq_same, add_sub_cancel_right, Pi.single_eq_same, mul_one,
              inv_mul_cancel₀ hξ]
          · have hj' : j - 1 ≠ i := fun h => hj (by rw [← h]; ring)
            rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj', mul_zero, mul_zero]
        rw [e]
        exact W.smul_mem _ (hY _ hi)
      have hall : ∀ m : ℕ, (Pi.single (i₀ + (m : ZMod n)) (1 : k) : ZMod n → k) ∈ W := by
        intro m
        induction m with
        | zero => simpa using hsingle0
        | succ m ih =>
          have h1 := hstep _ ih
          have e : i₀ + ((m + 1 : ℕ) : ZMod n) = i₀ + (m : ZMod n) + 1 := by
            push_cast
            ring
          rw [e]
          exact h1
      have hevery : ∀ i : ZMod n, (Pi.single i (1 : k) : ZMod n → k) ∈ W := by
        intro i
        have h1 := hall (i - i₀).val
        rw [ZMod.natCast_zmod_val, add_sub_cancel] at h1
        exact h1
      rw [eq_top_iff]
      intro w _
      have e : w = ∑ i, w i • (Pi.single i (1 : k) : ZMod n → k) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [e]
      exact W.sum_mem (fun i _ => W.smul_mem _ (hevery i))
