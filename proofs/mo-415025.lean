import OMAStatements.S_mo_415025
import Mathlib

open Filter

namespace OMA.Aux415025

lemma pow_dvd_fact (p : ℕ) (hp : p.Prime) : ∀ k : ℕ, p ^ k ∣ (p * k).factorial := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨j, hj⟩ : ∃ j, p * (k + 1) = j + 1 :=
      ⟨p * (k + 1) - 1, by
        have h0 : 0 < p * (k + 1) := Nat.mul_pos hp.pos (by omega)
        omega⟩
    have hle : p * k ≤ j := by
      have h1 : p * (k + 1) = p * k + p := by ring
      have h2 := hp.pos
      omega
    rw [hj, Nat.factorial_succ, ← hj, pow_succ, mul_comm (p ^ k) p]
    exact mul_dvd_mul (Dvd.intro _ rfl) (ih.trans (Nat.factorial_dvd_factorial hle))

lemma norm_bound (p : ℕ) [hp : Fact p.Prime] (k N c : ℕ) (h : p * k ≤ N) :
    ‖((c * N.factorial : ℕ) : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ k := by
  obtain ⟨d, hd⟩ := (pow_dvd_fact p hp.out k).trans (Nat.factorial_dvd_factorial h)
  have e : ((c * N.factorial : ℕ) : ℚ_[p]) = (p : ℚ_[p]) ^ k * ((c * d : ℕ) : ℚ_[p]) := by
    rw [hd]
    push_cast
    ring
  rw [e, norm_mul, norm_pow, Padic.norm_p]
  have hc : ‖((c * d : ℕ) : ℚ_[p])‖ ≤ 1 := by
    have h1 := Padic.norm_int_le_one (p := p) ((c * d : ℕ) : ℤ)
    simpa using h1
  have hnn : 0 ≤ ((p : ℝ)⁻¹) ^ k := by positivity
  calc ((p : ℝ)⁻¹) ^ k * ‖((c * d : ℕ) : ℚ_[p])‖
      ≤ ((p : ℝ)⁻¹) ^ k * 1 := mul_le_mul_of_nonneg_left hc hnn
    _ = ((p : ℝ)⁻¹) ^ k := mul_one _

lemma tendsto_zero (p : ℕ) [hp : Fact p.Prime] (c : ℕ → ℕ) (s : ℕ) :
    Tendsto (fun N : ℕ => ((c N * (N + s).factorial : ℕ) : ℚ_[p])) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp1 : ((p : ℝ)⁻¹) < 1 := by
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    exact inv_lt_one_of_one_lt₀ h1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp1
  refine ⟨p * k, fun N hN => ?_⟩
  rw [dist_zero_right]
  exact lt_of_le_of_lt (norm_bound p k (N + s) (c N) (by omega)) hk

end OMA.Aux415025

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  intro p hp
  constructor
  · have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, n * n.factorial + 1 = N.factorial := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Nat.factorial_succ]
        have e : (N + 1) * N.factorial = N * N.factorial + N.factorial := by ring
        rw [e]
        linarith [ih]
    have hcast : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p])
        = ((1 * (N + 0).factorial : ℕ) : ℚ_[p]) - 1 := by
      intro N
      rw [eq_sub_iff_add_eq]
      have h0 := hsum N
      simp only [one_mul, add_zero]
      exact_mod_cast h0
    have ht := (OMA.Aux415025.tendsto_zero p (fun _ => 1) 0).sub
      (tendsto_const_nhds (x := (1 : ℚ_[p])))
    rw [zero_sub] at ht
    exact ht.congr (fun N => (hcast N).symm)
  · have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), n.factorial * (n ^ 2 + 1)
        = 1 + N * (N + 1).factorial := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, Nat.factorial_succ (N + 1)]
        ring
    apply (Filter.tendsto_add_atTop_iff_nat 1).mp
    have hcast : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p])
        = 1 + ((N * (N + 1).factorial : ℕ) : ℚ_[p]) := by
      intro N
      have h0 := hsum N
      exact_mod_cast h0
    have ht := (tendsto_const_nhds (x := (1 : ℚ_[p]))).add
      (OMA.Aux415025.tendsto_zero p (fun N => N) 1)
    rw [add_zero] at ht
    exact ht.congr (fun N => (hcast N).symm)
