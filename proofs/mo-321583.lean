import OMAStatements.S_mo_321583
import Mathlib

namespace OMA.Aux321583

theorem flip (c x : ℝ) (hx : 1 < x) : c / (1 - x) = -(c * x⁻¹ / (1 - x⁻¹)) := by
  have hx0 : x ≠ 0 := by positivity
  have h2 : x - 1 ≠ 0 := by
    intro h
    linarith
  have e : 1 - x⁻¹ = (x - 1) / x := by
    field_simp
  have hL : c / (1 - x) = -(c / (x - 1)) := by
    rw [← neg_sub x 1, div_neg]
  have hR : c * x⁻¹ / (1 - x⁻¹) = c / (x - 1) := by
    rw [e]
    field_simp
  rw [hL, hR]

theorem split (c x : ℝ) (h : 1 - x ≠ 0) : c / (1 - x) = c + c * x / (1 - x) := by
  field_simp
  ring

end OMA.Aux321583

theorem OMA.solution : type_of% @OMA.S_mo_321583.main := by
  intro a q
  refine ⟨?_, ?_⟩
  · intro hq
    have hq0 : (0:ℝ) < q := by linarith
    have hr : ‖q⁻¹‖ < 1 := by
      rw [norm_inv, Real.norm_of_nonneg hq0.le]
      exact inv_lt_one_of_one_lt₀ hq
    have hterm : ∀ n : ℕ+, (n : ℝ) ^ a / (1 - q ^ (n : ℕ))
        = -((n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) := by
      intro n
      rw [inv_pow]
      exact OMA.Aux321583.flip _ _ (one_lt_pow₀ hq n.ne_zero)
    have hsumN := summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℝ) a hr
    have hsum : Summable (fun n : ℕ+ => (n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) :=
      hsumN.comp_injective PNat.coe_injective
    have hfun : (fun n : ℕ+ => (n : ℝ) ^ a / (1 - q ^ (n : ℕ)))
        = fun n : ℕ+ => -((n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) := funext hterm
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact hsum.neg
    · rw [hfun, tsum_neg, tsum_pow_div_one_sub_eq_tsum_sigma hr a]
  · intro hq0 hq1
    have hr : ‖q‖ < 1 := by
      rw [Real.norm_of_nonneg hq0.le]
      exact hq1
    have hsumN := summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℝ) a hr
    have hsum : Summable (fun n : ℕ+ => (n : ℝ) ^ a * q ^ (n : ℕ) / (1 - q ^ (n : ℕ))) :=
      hsumN.comp_injective PNat.coe_injective
    have hne : ∀ n : ℕ, 1 ≤ n → 1 - q ^ n ≠ 0 := by
      intro n hn
      have hlt : q ^ n < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
      intro h
      linarith
    refine ⟨?_, ?_, hsum, tsum_pow_div_one_sub_eq_tsum_sigma hr a⟩
    · intro hS
      have hdiff := hS.sub hsum
      have h2 : Summable (fun n : ℕ+ => (n : ℝ) ^ a) := by
        refine hdiff.congr (fun n => ?_)
        rw [OMA.Aux321583.split ((n : ℝ) ^ a) (q ^ (n : ℕ)) (hne n n.pos)]
        ring
      have hev := (h2.tendsto_cofinite_zero).eventually
        (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))
      rw [Filter.eventually_cofinite] at hev
      have huniv : {n : ℕ+ | ¬ ((n : ℝ) ^ a < 1)} = Set.univ := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, not_lt]
        exact one_le_pow₀ (Nat.one_le_cast.mpr n.pos)
      rw [huniv] at hev
      exact Set.infinite_univ hev
    · intro N
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      exact OMA.Aux321583.split _ _ (hne n (Finset.mem_Icc.mp hn).1)
