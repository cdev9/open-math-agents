import OMAStatements.S_mo_299939
import Mathlib

namespace OMA.Aux299939

lemma row (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (h : A * A.transpose = 1) (i : Fin n) :
    ∃ j, (A i j = 1 ∨ A i j = -1) ∧ ∀ k, k ≠ j → A i k = 0 := by
  have hsum : ∑ j, A i j * A i j = 1 := by
    have h1 := congrFun (congrFun h i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
    exact h1
  obtain ⟨j, hj⟩ : ∃ j, A i j ≠ 0 := by
    by_contra hc
    push_neg at hc
    simp [hc] at hsum
  have hsplit : A i j * A i j + ∑ k ∈ Finset.univ.erase j, A i k * A i k = 1 :=
    (Finset.add_sum_erase Finset.univ (fun k => A i k * A i k) (Finset.mem_univ j)).trans hsum
  have hge : 1 ≤ A i j * A i j := by
    rcases lt_or_gt_of_ne hj with h1 | h1 <;> nlinarith
  have hrest_nonneg : 0 ≤ ∑ k ∈ Finset.univ.erase j, A i k * A i k :=
    Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
  have hrest0 : ∑ k ∈ Finset.univ.erase j, A i k * A i k = 0 := by linarith
  have hjj : A i j * A i j = 1 := by linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (A i k))).mp hrest0
  refine ⟨j, mul_self_eq_one_iff.mp hjj, ?_⟩
  intro k hk
  have h2 := hz k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  exact mul_self_eq_zero.mp h2

end OMA.Aux299939

theorem OMA.solution : type_of% @OMA.S_mo_299939.main := by
  intro n A
  constructor
  · intro h
    choose σf hσ using OMA.Aux299939.row n A h
    have hne : ∀ i, A i (σf i) ≠ 0 := by
      intro i
      rcases (hσ i).1 with h1 | h1 <;> rw [h1] <;> norm_num
    have hinj : Function.Injective σf := by
      intro i k hik
      by_contra hne'
      have h0 := congrFun (congrFun h i) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at h0
      rw [Matrix.one_apply_ne hne'] at h0
      rw [Finset.sum_eq_single (σf i) (fun j _ hj => by rw [(hσ i).2 j hj, zero_mul])
        (fun hni => absurd (Finset.mem_univ _) hni)] at h0
      have a2 : A k (σf i) ≠ 0 := by
        rw [hik]
        exact hne k
      exact (mul_ne_zero (hne i) a2) h0
    have hbij : Function.Bijective σf := Finite.injective_iff_bijective.mp hinj
    refine ⟨Equiv.ofBijective σf hbij, fun i => A i (σf i), fun i => (hσ i).1, ?_⟩
    intro i j
    show A i j = if j = σf i then A i (σf i) else 0
    split_ifs with hj
    · rw [hj]
    · exact (hσ i).2 j hj
  · rintro ⟨σ, ε, hε, hA⟩
    ext i k
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hA]
    rw [Finset.sum_eq_single (σ i) (fun j _ hj => by rw [if_neg hj, zero_mul])
      (fun hni => absurd (Finset.mem_univ _) hni)]
    rw [if_pos rfl]
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl, Matrix.one_apply_eq]
      rcases hε i with h1 | h1 <;> rw [h1] <;> norm_num
    · have hne : σ i ≠ σ k := fun h1 => hik (σ.injective h1)
      rw [if_neg hne, mul_zero, Matrix.one_apply_ne hik]
