import OMAStatements.S_mo_314180
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314180.main := by
  rintro ⟨f, hf, h⟩
  have hval : ∀ n : ℕ, 0 < n → f (1 / (n : ℝ)) = Real.sqrt ((n : ℝ) ^ 2 + 1) := by
    intro n hn
    have h0 := h (n : ℤ) 1 (by exact_mod_cast hn.ne') isCoprime_one_right
    simpa using h0
  have htend : Filter.Tendsto (fun n : ℕ => f (1 / (n : ℝ))) Filter.atTop (nhds (f 0)) :=
    (hf.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
  have hev : ∀ᶠ n : ℕ in Filter.atTop, f (1 / (n : ℝ)) < f 0 + 1 :=
    htend.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨m, hm⟩ := exists_nat_gt (f 0 + 1)
  have hM := hN (max N (m + 1)) (le_max_left _ _)
  have hpos : 0 < max N (m + 1) := lt_of_lt_of_le (Nat.succ_pos m) (le_max_right _ _)
  rw [hval _ hpos] at hM
  have hposR : (0 : ℝ) < ((max N (m + 1) : ℕ) : ℝ) := by exact_mod_cast hpos
  have h1 : ((max N (m + 1) : ℕ) : ℝ) ≤ Real.sqrt (((max N (m + 1) : ℕ) : ℝ) ^ 2 + 1) :=
    (Real.le_sqrt' hposR).mpr (by linarith)
  have h2 : (m : ℝ) + 1 ≤ ((max N (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right N (m + 1)
  linarith
