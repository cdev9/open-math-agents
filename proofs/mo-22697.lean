import OMAStatements.S_mo_22697
import Mathlib

namespace OMA.Aux22697

open OMA.S_mo_22697

lemma norm_single {d : ℕ} (i0 : Fin d) (c : ℤ) :
    latticeNorm (Pi.single i0 c : Fin d → ℤ) = c.natAbs := by
  unfold latticeNorm
  rw [Finset.sum_eq_single i0]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb]
    rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

end OMA.Aux22697

open OMA.S_mo_22697 in
open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_22697.main := by
  intro d hd g K hg hK hsum hS hle
  obtain ⟨i0⟩ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ → (Fin d → ℤ), ∀ k, q k = Pi.single i0 (k : ℤ) := ⟨_, fun _ => rfl⟩
  have hqn : ∀ a b : ℕ, a ≤ b → latticeNorm (q a - q b) = b - a := by
    intro a b hab
    rw [hq, hq, ← Pi.single_sub, OMA.Aux22697.norm_single]
    have e : ((a : ℤ) - b) = -((b - a : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hab]
      ring
    rw [e, Int.natAbs_neg, Int.natAbs_natCast]
  have hqn2 : ∀ a b : ℕ, b ≤ a → latticeNorm (q a - q b) = a - b := by
    intro a b hab
    rw [hq, hq, ← Pi.single_sub, OMA.Aux22697.norm_single]
    have e : ((a : ℤ) - b) = ((a - b : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hab]
      ring
    rw [e, Int.natAbs_natCast]
  have hqinj : Function.Injective q := by
    intro a b hab
    have h := congrFun hab i0
    rw [hq, hq, Pi.single_eq_same, Pi.single_eq_same] at h
    exact_mod_cast h
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, ∀ k, G k = g ((k : ℕ) : ℝ≥0) := ⟨_, fun _ => rfl⟩
  have hGpos : ∀ k, 0 < G k := fun k => by rw [hG]; exact hg _
  have hG0 : G 0 = g 0 := by rw [hG]; simp
  have hG1 : G 1 = g 1 := by rw [hG]; simp
  have key : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 2), G k * G (n + 1 - k) + G (n + 2) * G 1
      ≤ K * G (n + 1) := by
    intro n
    have h1 := hle (q 0) (q (n + 1))
    have h2 := (hS (q 0) (q (n + 1))).sum_le_tsum ((Finset.range (n + 3)).image q)
      (fun z _ => (mul_pos (hg (latticeNorm (q 0 - z))) (hg (latticeNorm (z - q (n + 1))))).le)
    rw [Finset.sum_image (fun a _ b _ hab => hqinj hab)] at h2
    have h3 : ∑ k ∈ Finset.range (n + 3),
        g (latticeNorm (q 0 - q k)) * g (latticeNorm (q k - q (n + 1)))
        = ∑ k ∈ Finset.range (n + 2), G k * G (n + 1 - k) + G (n + 2) * G 1 := by
      rw [Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' : k < n + 2 := Finset.mem_range.mp hk
        rw [hqn 0 k (Nat.zero_le k), hqn k (n + 1) (by omega), hG, hG, Nat.sub_zero]
      · rw [hqn 0 (n + 2) (Nat.zero_le _), hqn2 (n + 2) (n + 1) (by omega), hG, hG, Nat.sub_zero]
        have e : n + 2 - (n + 1) = 1 := by omega
        rw [e]
    rw [h3] at h2
    have h4 : K * g (latticeNorm (q 0 - q (n + 1))) = K * G (n + 1) := by
      rw [hqn 0 (n + 1) (Nat.zero_le _), hG, Nat.sub_zero]
    linarith
  have hKG : 2 * G 0 < K := by
    have h := key 0
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    have h' : (2 * G 0 + G 2) * G 1 ≤ K * G 1 := by
      have e : (0 : ℝ) + G 0 * G (0 + 1 - 0) + G 1 * G (0 + 1 - 1) + G (0 + 2) * G 1
          = (2 * G 0 + G 2) * G 1 := by
        norm_num
        ring
      linarith
    have h'' := le_of_mul_le_mul_right h' (hGpos 1)
    linarith [hGpos 2]
  have hD : 0 < K - 2 * G 0 := by linarith
  have step2 : ∀ n : ℕ, G 1 * G n ≤ K * G (n + 1) := by
    intro n
    have h := key n
    have hs : G 1 * G (n + 1 - 1) ≤ ∑ k ∈ Finset.range (n + 2), G k * G (n + 1 - k) :=
      Finset.single_le_sum (f := fun k => G k * G (n + 1 - k))
        (fun k _ => (mul_pos (hGpos k) (hGpos _)).le) (Finset.mem_range.mpr (by omega))
    rw [Nat.add_sub_cancel] at hs
    have hp := mul_pos (hGpos (n + 2)) (hGpos 1)
    linarith
  have step3 : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), G (j + 1) * G (m - j + 1)
      ≤ (K - 2 * G 0) * G (m + 2) := by
    intro m
    have h := key (m + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h
    have e1 : ∑ j ∈ Finset.range (m + 1), G (j + 1) * G (m + 1 + 1 - (j + 1))
        = ∑ j ∈ Finset.range (m + 1), G (j + 1) * G (m - j + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < m + 1 := Finset.mem_range.mp hj
      have e : m + 1 + 1 - (j + 1) = m - j + 1 := by omega
      rw [e]
    rw [e1] at h
    have e2 : m + 1 + 1 - 0 = m + 2 := by omega
    have e3 : m + 1 + 1 - (m + 1 + 1) = 0 := by omega
    rw [e2, e3] at h
    have hp := mul_pos (hGpos (m + 1 + 2)) (hGpos 1)
    have e4 : G (m + 1 + 1) = G (m + 2) := rfl
    rw [e4] at h
    nlinarith
  refine ⟨by rw [← hG0]; exact hKG, ?_, ?_⟩
  · intro n
    rw [← hG1, div_le_div_iff₀ hK (hg _)]
    have h := step2 n
    rw [hG n, hG (n + 1)] at h
    linarith
  · intro n
    rw [← hG1, ← hG0, ← hG (n + 1)]
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero =>
        simp
      | succ m =>
        have h := step3 m
        have hsum : ∑ j ∈ Finset.range (m + 1),
            ((catalan j : ℝ) * G 1 ^ (j + 1) / (K - 2 * G 0) ^ j)
              * ((catalan (m - j) : ℝ) * G 1 ^ (m - j + 1) / (K - 2 * G 0) ^ (m - j))
            ≤ ∑ j ∈ Finset.range (m + 1), G (j + 1) * G (m - j + 1) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j < m + 1 := Finset.mem_range.mp hj
          apply mul_le_mul (ih j (by omega)) (ih (m - j) (by omega))
            (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_pos (hGpos 1) _).le)
              (pow_pos hD _).le)
            (hGpos _).le
        have heq : ∑ j ∈ Finset.range (m + 1),
            ((catalan j : ℝ) * G 1 ^ (j + 1) / (K - 2 * G 0) ^ j)
              * ((catalan (m - j) : ℝ) * G 1 ^ (m - j + 1) / (K - 2 * G 0) ^ (m - j))
            = (catalan (m + 1) : ℝ) * G 1 ^ (m + 2) / (K - 2 * G 0) ^ m := by
          rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (m - i)) (m + 1)]
          push_cast
          rw [Finset.sum_mul, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : j < m + 1 := Finset.mem_range.mp hj
          obtain ⟨r, hr⟩ : ∃ r, m = j + r := ⟨m - j, by omega⟩
          have e : m - j = r := by omega
          rw [e, hr]
          have hDne : (K - 2 * G 0) ≠ 0 := hD.ne'
          field_simp
          ring
        rw [heq] at hsum
        have h5 := le_trans hsum h
        rw [div_le_iff₀ (pow_pos hD m)] at h5
        rw [div_le_iff₀ (pow_pos hD (m + 1))]
        calc (catalan (m + 1) : ℝ) * G 1 ^ (m + 1 + 1)
            = (catalan (m + 1) : ℝ) * G 1 ^ (m + 2) := rfl
          _ ≤ (K - 2 * G 0) * G (m + 2) * (K - 2 * G 0) ^ m := h5
          _ = G (m + 1 + 1) * (K - 2 * G 0) ^ (m + 1) := by
            rw [pow_succ]
            ring
