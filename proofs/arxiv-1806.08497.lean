import OMAStatements.S_arxiv_1806_08497
import Mathlib

namespace OMA.Aux180608497

open OMA.S_arxiv_1806_08497

lemma part1 (t l : ℝ) (ht : 0 ≤ t) (h : t = 0 ∨ l < -Real.log (1 - Real.exp (-t))) :
    HasSum (fun k : ℕ => Real.exp (l * (k + 1)) * law t k)
      (1 + Real.exp (t - l) - Real.exp t)⁻¹ := by
  have hE : 0 < Real.exp l := Real.exp_pos l
  have hF : 0 < Real.exp t := Real.exp_pos t
  have hq0 : 0 ≤ 1 - Real.exp (-t) := by
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hr0 : 0 ≤ Real.exp l * (1 - Real.exp (-t)) := mul_nonneg hE.le hq0
  have hr1 : Real.exp l * (1 - Real.exp (-t)) < 1 := by
    rcases h with h | h
    · rw [h]
      simp
    · rcases eq_or_lt_of_le hq0 with h0 | h0
      · rw [← h0]
        simp
      · have h1 : Real.exp l < Real.exp (-Real.log (1 - Real.exp (-t))) := Real.exp_lt_exp.mpr h
        rw [Real.exp_neg (Real.log (1 - Real.exp (-t))), Real.exp_log h0] at h1
        have h2 := mul_lt_mul_of_pos_right h1 h0
        rwa [inv_mul_cancel₀ h0.ne'] at h2
  have hsum := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (l - t))
  have hLT : Real.exp (l - t) = Real.exp l * Real.exp (-t) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hfun : (fun k : ℕ => Real.exp (l * (k + 1)) * law t k)
      = fun k : ℕ => Real.exp (l - t) * (Real.exp l * (1 - Real.exp (-t))) ^ k := by
    funext k
    unfold law
    have e1 : Real.exp (l * ((k : ℝ) + 1)) = Real.exp l ^ k * Real.exp l := by
      have e2 : l * ((k : ℝ) + 1) = (k : ℝ) * l + l := by ring
      rw [e2, Real.exp_add, Real.exp_nat_mul]
    rw [e1, hLT, mul_pow]
    ring
  have hneg : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  have hTL : Real.exp (t - l) = Real.exp t / Real.exp l := Real.exp_sub t l
  have hD : 1 + Real.exp t / Real.exp l - Real.exp t
      = (1 - Real.exp l * (1 - (Real.exp t)⁻¹)) * (Real.exp t / Real.exp l) := by
    field_simp
    ring
  have hval : Real.exp (l - t) * (1 - Real.exp l * (1 - Real.exp (-t)))⁻¹
      = (1 + Real.exp (t - l) - Real.exp t)⁻¹ := by
    rw [hLT, hTL, hneg, hD, mul_inv, inv_div]
    ring
  rw [hval] at hsum
  rw [hfun]
  exact hsum

lemma part2 : ∃ C : ℝ, ∀ m : ℕ, ∃ s : ℝ, HasSum (fun k : ℕ => law 2 (m + k)) s ∧
    s ≤ C * Real.exp (-(-Real.log (1 - Real.exp (-2)) / 2) * (m + 1)) := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 - Real.exp (-2) := ⟨_, rfl⟩
  have hne : Real.exp (-2) ≠ 0 := (Real.exp_pos _).ne'
  have hq0 : 0 < q := by
    have h1 : Real.exp (-2) < 1 := by
      have h2 : Real.exp (-2) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      rwa [Real.exp_zero] at h2
    rw [hq]
    linarith
  have hq1 : q < 1 := by
    have h1 := Real.exp_pos (-2)
    rw [hq]
    linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.exp (Real.log q / 2) := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    exact Real.exp_pos _
  have hw2 : w ^ 2 = q := by
    rw [hw, ← Real.exp_nat_mul]
    have e : ((2 : ℕ) : ℝ) * (Real.log q / 2) = Real.log q := by
      push_cast
      ring
    rw [e, Real.exp_log hq0]
  have hw1 : w ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    nlinarith
  rw [← hq]
  refine ⟨w⁻¹, fun m => ⟨q ^ m, ?_, ?_⟩⟩
  · have hs := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left (Real.exp (-2) * q ^ m)
    have hfun : (fun k : ℕ => law 2 (m + k)) = fun k : ℕ => Real.exp (-2) * q ^ m * q ^ k := by
      funext k
      unfold law
      rw [← hq, pow_add]
      ring
    have e : 1 - q = Real.exp (-2) := by
      rw [hq]
      ring
    have hval : Real.exp (-2) * q ^ m * (1 - q)⁻¹ = q ^ m := by
      rw [e]
      field_simp
    rw [hval] at hs
    rw [hfun]
    exact hs
  · have e : Real.exp (-(-Real.log q / 2) * ((m : ℝ) + 1)) = w ^ (m + 1) := by
      have e2 : -(-Real.log q / 2) * ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) * (Real.log q / 2) := by
        push_cast
        ring
      rw [e2, Real.exp_nat_mul, hw]
    rw [e, ← hw2, ← pow_mul, pow_succ]
    have e3 : w⁻¹ * (w ^ m * w) = w ^ m := by
      field_simp
    rw [e3]
    exact pow_le_pow_of_le_one hw0.le hw1 (by omega)

end OMA.Aux180608497

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_08497.main := by
  refine ⟨?_, OMA.Aux180608497.part2⟩
  intro t l ht hl h
  exact OMA.Aux180608497.part1 t l ht h
