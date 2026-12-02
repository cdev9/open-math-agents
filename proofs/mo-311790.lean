import OMAStatements.S_mo_311790
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_311790.main := by
  intro n hn
  constructor
  · intro hp k hk v hv i
    haveI : Fact n.Prime := ⟨hp⟩
    haveI : NeZero n := ⟨by omega⟩
    have step : ∀ m : ℕ, v (m • k) = v 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [succ_nsmul, hv, ih]
    have hi : ((i * k⁻¹).val) • k = i := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hk, mul_one]
    have h2 := step ((i * k⁻¹).val)
    rw [hi] at h2
    exact h2
  · intro h
    by_contra hnp
    obtain ⟨a, han, ha2, halt⟩ := Nat.exists_dvd_of_not_prime2 hn hnp
    haveI : NeZero n := ⟨by omega⟩
    have hk : (a : ZMod n) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have h3 := Nat.le_of_dvd (by omega) h0
      omega
    have hv : ∀ i : ZMod n,
        (fun j : ZMod n => if a ∣ j.val then (1:ℝ) else 0) (i + (a : ZMod n)) =
        (fun j : ZMod n => if a ∣ j.val then (1:ℝ) else 0) i := by
      intro i
      have hval : (i + (a : ZMod n)).val = (i.val + a) % n := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt halt]
      have hiff : a ∣ (i + (a : ZMod n)).val ↔ a ∣ i.val := by
        rw [hval, Nat.dvd_mod_iff han, Nat.dvd_add_self_right]
      simp only [hiff]
    have h1 := h (a : ZMod n) hk (fun j : ZMod n => if a ∣ j.val then (1:ℝ) else 0) hv 1
    have hone : (1 : ZMod n).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn]
    have ha1 : ¬ a ∣ 1 := by
      rw [Nat.dvd_one]
      omega
    simp only [hone, ZMod.val_zero, dvd_zero, if_true, if_neg ha1] at h1
    norm_num at h1
