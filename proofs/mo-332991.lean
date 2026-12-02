import OMAStatements.S_mo_332991
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332991.main := by
  intro d n
  constructor
  · refine ⟨fun _ l => EuclideanSpace.single l (1 : ℝ), ?_⟩
    intro v v' h
    funext i
    ext l
    have h0 := h i l
    simpa [EuclideanSpace.inner_single_left] using h0
  · intro k hk q
    have hex : ∃ i, k i < d := by
      by_contra hcon
      have hcon' : ∀ i, d ≤ k i := fun i => not_lt.mp (fun hlt => hcon ⟨i, hlt⟩)
      have hge : n * d ≤ ∑ i, k i := by
        calc n * d = ∑ _i : Fin n, d := by simp
          _ ≤ ∑ i, k i := Finset.sum_le_sum (fun i _ => hcon' i)
      omega
    obtain ⟨i, hi⟩ := hex
    have hSne : Submodule.span ℝ (Set.range (q i)) ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range (q i)))
          ≤ Fintype.card (Fin (k i)) := finrank_range_le_card (q i)
      rw [htop, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at h1
      omega
    have hOne : (Submodule.span ℝ (Set.range (q i)))ᗮ ≠ ⊥ := by
      intro hbot
      exact hSne (Submodule.orthogonal_eq_bot_iff.mp hbot)
    obtain ⟨u, huS, hu0⟩ := (Submodule.ne_bot_iff _).mp hOne
    have hqK : ∀ l, q i l ∈ (Submodule.span ℝ {u})ᗮ := by
      intro l
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have h0 := (Submodule.mem_orthogonal _ u).mp huS (q i l) (Submodule.subset_span ⟨l, rfl⟩)
      rw [real_inner_comm]
      exact h0
    refine ⟨i, (Submodule.span ℝ {u})ᗮ, ?_, (Submodule.span ℝ {u})ᗮ.reflection, ?_⟩
    · intro htop
      have h0 : u ∈ (Submodule.span ℝ {u})ᗮ := by
        rw [htop]
        exact Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h0
      exact hu0 (inner_self_eq_zero.mp h0)
    · intro v hnorm hinj hvW hne
      refine ⟨Function.update v i ((Submodule.span ℝ {u})ᗮ.reflection (v i)), ?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · rw [hj, Function.update_self, LinearIsometryEquiv.norm_map]
          exact hnorm i
        · rw [Function.update_of_ne hj]
          exact hnorm j
      · intro a b hab
        by_cases ha : a = i
        · by_cases hb : b = i
          · rw [ha, hb]
          · exfalso
            rw [ha, Function.update_self, Function.update_of_ne hb] at hab
            exact hne b hb hab.symm
        · by_cases hb : b = i
          · exfalso
            rw [hb, Function.update_self, Function.update_of_ne ha] at hab
            exact hne a ha hab
          · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
            exact hinj hab
      · intro heq
        have h1 := congrFun heq i
        rw [Function.update_self] at h1
        exact hvW ((Submodule.reflection_eq_self_iff (v i)).mp h1)
      · intro j l
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          have hq := Submodule.reflection_mem_subspace_eq_self (hqK l)
          calc inner ℝ (q j l) ((Submodule.span ℝ {u})ᗮ.reflection (v j))
              = inner ℝ ((Submodule.span ℝ {u})ᗮ.reflection (q j l))
                  ((Submodule.span ℝ {u})ᗮ.reflection (v j)) := by rw [hq]
            _ = inner ℝ (q j l) (v j) := LinearIsometryEquiv.inner_map_map _ _ _
        · rw [Function.update_of_ne hj]
