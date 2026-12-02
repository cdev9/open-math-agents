import OMAStatements.S_oeis_a397307
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a397307.main := by
  intro n hn
  classical
  unfold OMA.S_oeis_a397307.a
  apply Finset.card_bij (fun k _ => n - 2 ^ k)
  · intro k hk
    simp only [OMA.S_oeis_a397307.exponents, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hk1, hk2, hp⟩ := hk
    have h2 : 2 ≤ n - 2 ^ k := hp.two_le
    simp only [OMA.S_oeis_a397307.primeRepresentations, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.sub_le n (2 ^ k)), hp, k, hk1, hk2, ?_⟩
    generalize 2 ^ k = P at h2 ⊢
    omega
  · intro k1 hk1 k2 hk2 h
    simp only [OMA.S_oeis_a397307.exponents, Finset.mem_filter, Finset.mem_range] at hk1 hk2
    have h1 := hk1.2.2.two_le
    have h2 := hk2.2.2.two_le
    have h' : n - 2 ^ k1 = n - 2 ^ k2 := h
    have h3 : 2 ^ k1 = 2 ^ k2 := by
      generalize 2 ^ k1 = P at h1 h' ⊢
      generalize 2 ^ k2 = Q at h2 h' ⊢
      omega
    exact Nat.pow_right_injective (le_refl 2) h3
  · intro p hp
    simp only [OMA.S_oeis_a397307.primeRepresentations, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hp1, hpp, k, hk1, hk2, hk3⟩ := hp
    have h4 : n - 2 ^ k = p := by
      generalize 2 ^ k = P at hk3 ⊢
      omega
    refine ⟨k, ?_, h4⟩
    simp only [OMA.S_oeis_a397307.exponents, Finset.mem_filter, Finset.mem_range]
    exact ⟨hk1, hk2, by rw [h4]; exact hpp⟩
