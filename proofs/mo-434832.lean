import OMAStatements.S_mo_434832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434832.main := by
  intro n a
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · haveI : NeZero n := ⟨h.ne'⟩
    have h1 : orderOf a ∣ Fintype.card (ZMod n)ˣ := orderOf_dvd_card
    rwa [ZMod.card_units_eq_totient] at h1
