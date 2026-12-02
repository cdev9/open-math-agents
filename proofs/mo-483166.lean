import OMAStatements.S_mo_483166
import Mathlib

namespace OMA.Aux483166

noncomputable def g (A : Set ℕ) (n : ℕ) : ℝ :=
  A.indicator (fun m => (1 / 2 : ℝ) ^ (m + 1)) (n + 1)

theorem g_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ g A n := by
  unfold g
  exact Set.indicator_nonneg (fun m _ => by positivity) _

theorem g_le (A : Set ℕ) (n : ℕ) : g A n ≤ (1 / 2 : ℝ) ^ (n + 1 + 1) := by
  unfold g
  by_cases h : n + 1 ∈ A
  · exact le_of_eq (Set.indicator_of_mem h _)
  · rw [Set.indicator_of_notMem h]
    positivity

theorem tsum_geo : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1 + 1) = 1 / 2 := by
  have h : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1 + 1) = (1 / 4) * (1 / 2) ^ n := fun n => by ring
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_two]
  norm_num

theorem summ_geo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1 + 1)) := by
  have h : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1 + 1) = (1 / 4) * (1 / 2) ^ n := fun n => by ring
  simp_rw [h]
  exact summable_geometric_two.mul_left (1 / 4 : ℝ)

theorem g_summable (A : Set ℕ) : Summable (g A) :=
  Summable.of_nonneg_of_le (g_nonneg A) (g_le A) summ_geo

theorem g_add (A : Set ℕ) (n : ℕ) : g A n + g Aᶜ n = (1 / 2 : ℝ) ^ (n + 1 + 1) := by
  unfold g
  by_cases h : n + 1 ∈ A
  · have h' : n + 1 ∉ Aᶜ := fun hc => hc h
    rw [Set.indicator_of_mem h, Set.indicator_of_notMem h']
    ring
  · have h' : n + 1 ∈ Aᶜ := h
    rw [Set.indicator_of_notMem h, Set.indicator_of_mem h']
    ring

theorem tsum_add_compl (A : Set ℕ) : ∑' n, g A n + ∑' n, g Aᶜ n = 1 / 2 := by
  rw [← (g_summable A).tsum_add (g_summable Aᶜ)]
  simp_rw [g_add]
  exact tsum_geo

theorem pos_of_infinite (B : Set ℕ) (hB : B.Infinite) : 0 < ∑' n, g B n := by
  obtain ⟨m, hm, hm1⟩ := hB.exists_gt 0
  have h1 : 0 < g B (m - 1) := by
    unfold g
    have e : m - 1 + 1 = m := by omega
    rw [e, Set.indicator_of_mem hm]
    positivity
  exact lt_of_lt_of_le h1 ((g_summable B).le_tsum (m - 1) (fun j _ => g_nonneg B j))

end OMA.Aux483166

theorem OMA.solution : type_of% @OMA.S_mo_483166.main := by
  intro μ₀ hadd huniv hfin h01 A hA
  have hmu : OMA.S_mo_483166.mu μ₀ A = μ₀ A / 2 + ∑' n, OMA.Aux483166.g A n := rfl
  rw [hmu] at hA
  rcases h01 A with h0 | h1
  · have hc : μ₀ Aᶜ = 1 := by
      have h := hadd A Aᶜ disjoint_compl_right
      rw [Set.union_compl_self, huniv, h0] at h
      linarith
    have hinf : Aᶜ.Infinite := by
      intro hf
      have h := hfin Aᶜ hf
      linarith
    have hpos := OMA.Aux483166.pos_of_infinite Aᶜ hinf
    have hsum := OMA.Aux483166.tsum_add_compl A
    rw [h0] at hA
    linarith
  · have hinf : A.Infinite := by
      intro hf
      have h := hfin A hf
      linarith
    have hpos := OMA.Aux483166.pos_of_infinite A hinf
    rw [h1] at hA
    linarith
