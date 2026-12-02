import OMAStatements.S_mo_282457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp ha hna hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hA : ((6 * a : ℤ) : ZMod p) ≠ 0 := by
    intro h
    exact hna ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  push_cast at hA
  have h6 : (6 : ZMod p) ≠ 0 := left_ne_zero_of_mul hA
  have ha' : (a : ZMod p) ≠ 0 := right_ne_zero_of_mul hA
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    apply h6
    have e6 : (6 : ZMod p) = 2 * 3 := by norm_num
    rw [e6, h, zero_mul]
  have hD : ((a ^ 2 * r ^ 2 - (b ^ 2 - 4 * a * c) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  push_cast at hD
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective
    (-((a : ZMod p) * (r : ZMod p) + (b : ZMod p)) / ((2 : ZMod p) * (a : ZMod p)))
  have hn' : (n : ZMod p) * ((2 : ZMod p) * (a : ZMod p))
      = -((a : ZMod p) * (r : ZMod p) + (b : ZMod p)) := by
    rw [hn, div_mul_cancel₀ _ (mul_ne_zero h2 ha')]
  have e : 2 * (a : ZMod p) * (n : ZMod p) + (b : ZMod p) + (a : ZMod p) * (r : ZMod p) = 0 := by
    linear_combination hn'
  have h4 : 4 * (a : ZMod p) * ((a : ZMod p) * (n : ZMod p) ^ 2 + (b : ZMod p) * (n : ZMod p)
      + (c : ZMod p)) = 0 := by
    linear_combination hD + (2 * (a : ZMod p) * (n : ZMod p) + (b : ZMod p)
      - (a : ZMod p) * (r : ZMod p)) * e
  have key1 : (a : ZMod p) * (n : ZMod p) ^ 2 + (b : ZMod p) * (n : ZMod p) + (c : ZMod p) = 0 := by
    rcases mul_eq_zero.mp h4 with h | h
    · exfalso
      rcases mul_eq_zero.mp h with h | h
      · have e4 : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [e4] at h
        rcases mul_eq_zero.mp h with h | h <;> exact h2 h
      · exact ha' h
    · exact h
  have key2 : (a : ZMod p) * ((n : ZMod p) + (r : ZMod p)) ^ 2
      + (b : ZMod p) * ((n : ZMod p) + (r : ZMod p)) + (c : ZMod p) = 0 := by
    linear_combination key1 + (r : ZMod p) * e
  refine ⟨n, ?_, ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    exact key1
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    exact key2
