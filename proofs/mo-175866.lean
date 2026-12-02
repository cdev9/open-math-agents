import OMAStatements.S_mo_175866
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_175866.main := by
  intro d n P
  constructor
  · constructor
    · rintro ⟨l, hl⟩
      by_cases hall : ∀ i, l i = 0
      · refine ⟨fun _ => 0, fun _ => 0, ?_⟩
        intro i k
        have h0 : P i ⬝ᵥ P i = 0 := by
          have h9 : P i ⬝ᵥ P i = l i * l i := hl i i
          rw [h9, hall i, mul_zero]
        have h1 : P i = 0 := dotProduct_self_eq_zero.mp h0
        rw [h1]
        simp
      · push_neg at hall
        obtain ⟨j₀, hj₀⟩ := hall
        refine ⟨fun i => l i / l j₀, fun k => P j₀ k, ?_⟩
        intro i k
        have hw : (P i - (l i / l j₀) • P j₀) ⬝ᵥ (P i - (l i / l j₀) • P j₀) = 0 := by
          have hii : P i ⬝ᵥ P i = l i * l i := hl i i
          have hij : P i ⬝ᵥ P j₀ = l i * l j₀ := hl i j₀
          have hji : P j₀ ⬝ᵥ P i = l j₀ * l i := hl j₀ i
          have hjj : P j₀ ⬝ᵥ P j₀ = l j₀ * l j₀ := hl j₀ j₀
          simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, hii, hij, hji, hjj]
          field_simp
          ring
        have hz := dotProduct_self_eq_zero.mp hw
        have hk := congrFun hz k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
        linarith
    · rintro ⟨a, u, hP⟩
      refine ⟨fun i => a i * Real.sqrt (∑ k, u k * u k), ?_⟩
      intro i j
      have hs : Real.sqrt (∑ k, u k * u k) * Real.sqrt (∑ k, u k * u k) = ∑ k, u k * u k :=
        Real.mul_self_sqrt (Finset.sum_nonneg (fun k _ => mul_self_nonneg (u k)))
      have hdot : OMA.S_mo_175866.covariance P i j = a i * a j * ∑ k, u k * u k := by
        show ∑ k, P i k * P j k = a i * a j * ∑ k, u k * u k
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [hP i k, hP j k]
        ring
      rw [hdot]
      calc a i * a j * ∑ k, u k * u k
          = a i * a j * (Real.sqrt (∑ k, u k * u k) * Real.sqrt (∑ k, u k * u k)) := by rw [hs]
        _ = a i * Real.sqrt (∑ k, u k * u k) * (a j * Real.sqrt (∑ k, u k * u k)) := by ring
  · intro j hjj ⟨l, hl⟩ i k
    have hjj' : OMA.S_mo_175866.covariance P j j = l j * l j := hl j j
    have hs : Real.sqrt (OMA.S_mo_175866.covariance P j j)
        * Real.sqrt (OMA.S_mo_175866.covariance P j j) = l j * l j := by
      rw [Real.mul_self_sqrt hjj.le, hjj']
    have hs0 : Real.sqrt (OMA.S_mo_175866.covariance P j j) ≠ 0 := (Real.sqrt_pos.mpr hjj).ne'
    rw [hl i k, hl i j, hl k j]
    generalize Real.sqrt (OMA.S_mo_175866.covariance P j j) = s at hs hs0
    field_simp
    first
      | linear_combination (l i * l k) * hs
      | linear_combination (-(l i * l k)) * hs
