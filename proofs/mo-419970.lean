import OMAStatements.S_mo_419970
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419970.main := by
  intro p k n hp
  have h0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  obtain ⟨q, hq, hnq, hmod⟩ := Nat.exists_prime_gt_modEq_one n h0
  exact ⟨q, hq, hnq, hmod⟩
