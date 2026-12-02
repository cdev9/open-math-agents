import OMAStatements.S_mo_315759
import Mathlib

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_315759.main := by
  intro a b C hab hb hlim
  have hex : ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ (2 : ℝ) ^ j ≤ a k / b k := by
    intro j
    have h1 := (tendsto_atTop.mp hlim ((2 : ℝ) ^ j)).and (eventually_ge_atTop j)
    obtain ⟨k, hk1, hk2⟩ := h1.exists
    exact ⟨k, hk2, hk1⟩
  choose k hkj hk2 using hex
  have hapos : ∀ j, 0 < a (k j) := by
    intro j
    have h1 : (0 : ℝ) < a (k j) / b (k j) := lt_of_lt_of_le (by positivity) (hk2 j)
    by_contra hneg
    have h0 : a (k j) = 0 := le_antisymm (not_lt.mp hneg) (hab (k j)).1
    rw [h0, zero_div] at h1
    exact lt_irrefl _ h1
  have hnpos : ∀ j, 0 < ⌈1 / a (k j)⌉₊ := by
    intro j
    exact Nat.ceil_pos.mpr (by have := hapos j; positivity)
  have hn1 : ∀ j, 1 ≤ (⌈1 / a (k j)⌉₊ : ℝ) * a (k j) := by
    intro j
    have h1 : 1 / a (k j) ≤ (⌈1 / a (k j)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 (hapos j).le
    have e : 1 / a (k j) * a (k j) = 1 := one_div_mul_cancel (hapos j).ne'
    linarith
  have hn2 : ∀ j, (⌈1 / a (k j)⌉₊ : ℝ) * b (k j) ≤ (1 + C) * (1 / 2) ^ j := by
    intro j
    have hA := hapos j
    have hB := hb (k j)
    have hP : (0 : ℝ) < 2 ^ j := by positivity
    have h1 : (⌈1 / a (k j)⌉₊ : ℝ) < 1 / a (k j) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 ^ j * b (k j) ≤ a (k j) := by
      have h := hk2 j
      rwa [le_div_iff₀ hB] at h
    have h3 : b (k j) ≤ a (k j) / 2 ^ j := by
      rw [le_div_iff₀ hP]
      linarith
    have h4 : b (k j) / a (k j) ≤ 1 / 2 ^ j := by
      rw [div_le_div_iff₀ hA hP]
      linarith
    have h5 : a (k j) / 2 ^ j ≤ C / 2 ^ j := by
      apply div_le_div_of_nonneg_right (hab (k j)).2 hP.le
    have h6 : (⌈1 / a (k j)⌉₊ : ℝ) * b (k j) ≤ (1 / a (k j) + 1) * b (k j) :=
      mul_le_mul_of_nonneg_right h1.le hB.le
    have h7 : (1 / a (k j) + 1) * b (k j) = b (k j) / a (k j) + b (k j) := by
      field_simp
    have h8 : (1 + C) * (1 / 2 : ℝ) ^ j = 1 / 2 ^ j + C / 2 ^ j := by
      rw [one_div_pow]
      ring
    rw [h8]
    linarith
  haveI hinf : Infinite (Σ j : ℕ, Fin ⌈1 / a (k j)⌉₊) :=
    Infinite.of_injective
      (fun j : ℕ => (⟨j, ⟨0, hnpos j⟩⟩ : Σ j : ℕ, Fin ⌈1 / a (k j)⌉₊))
      (fun i j h => congrArg Sigma.fst h)
  obtain ⟨den⟩ := nonempty_denumerable (Σ j : ℕ, Fin ⌈1 / a (k j)⌉₊)
  obtain ⟨e⟩ : Nonempty (ℕ ≃ (Σ j : ℕ, Fin ⌈1 / a (k j)⌉₊)) := ⟨(Denumerable.eqv _).symm⟩
  have key : ∀ g : ℕ → ℝ, (∀ i, 0 ≤ g i) →
      (Summable (fun m => g (k (e m).1)) ↔
        Summable (fun j => (⌈1 / a (k j)⌉₊ : ℝ) * g (k j))) := by
    intro g hg
    have h1 : Summable (fun m => g (k (e m).1)) ↔
        Summable (fun x : (Σ j : ℕ, Fin ⌈1 / a (k j)⌉₊) => g (k x.1)) :=
      e.summable_iff (f := fun x : (Σ j : ℕ, Fin ⌈1 / a (k j)⌉₊) => g (k x.1))
    rw [h1, summable_sigma_of_nonneg (fun x => hg _)]
    have h2 : ∀ j : ℕ, (∑' y : Fin ⌈1 / a (k j)⌉₊, g (k j)) = (⌈1 / a (k j)⌉₊ : ℝ) * g (k j) := by
      intro j
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    constructor
    · rintro ⟨_, h⟩
      exact h.congr (fun j => h2 j)
    · intro h
      exact ⟨fun j => (hasSum_fintype _).summable, h.congr (fun j => (h2 j).symm)⟩
  refine ⟨fun m => k (e m).1, ?_, ?_, ?_⟩
  · have hfst : Tendsto (fun x : (Σ j : ℕ, Fin ⌈1 / a (k j)⌉₊) => x.1) cofinite cofinite := by
      apply Filter.Tendsto.cofinite_of_finite_preimage_singleton
      intro j
      apply Set.Finite.subset (Set.finite_range
        (fun y : Fin ⌈1 / a (k j)⌉₊ => (⟨j, y⟩ : Σ j : ℕ, Fin ⌈1 / a (k j)⌉₊)))
      rintro ⟨j', y⟩ hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨y, rfl⟩
    have he : Tendsto e cofinite cofinite := e.injective.tendsto_cofinite
    have hk : Tendsto k atTop atTop := tendsto_atTop_mono hkj tendsto_id
    have hmid : Tendsto (fun m => (e m).1) atTop atTop := by
      rw [← Nat.cofinite_eq_atTop]
      exact hfst.comp he
    exact hk.comp hmid
  · intro hs
    have h := (key a (fun i => (hab i).1)).mp hs
    have ht := h.tendsto_atTop_zero
    obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds (zero_lt_one' ℝ))).exists
    linarith [hn1 j]
  · apply (key b (fun i => (hb i).le)).mpr
    apply Summable.of_nonneg_of_le
      (fun j => mul_nonneg (Nat.cast_nonneg _) (hb (k j)).le) hn2
    exact summable_geometric_two.mul_left (1 + C)
