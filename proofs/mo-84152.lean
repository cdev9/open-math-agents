import OMAStatements.S_mo_84152
import Mathlib

namespace OMA.Aux84152

theorem desc (q : ℕ) (a : ℤ) (hq : q.Prime) (ha : ¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) :
    ∀ (N : ℕ) (m n d : ℤ), d.natAbs ≤ N → n ^ 2 = q * m ^ 2 + a * d ^ 2 → d = 0 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  intro N
  induction N with
  | zero =>
    intro m n d hd _
    exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp hd)
  | succ N ih =>
    intro m n d hd h
    by_contra hdne
    by_cases hdvd : (q : ℤ) ∣ d
    · obtain ⟨d', rfl⟩ := hdvd
      have hd'ne : d' ≠ 0 := fun h0 => hdne (by rw [h0, mul_zero])
      have h1 : (q : ℤ) ∣ n ^ 2 := ⟨m ^ 2 + a * q * d' ^ 2, by rw [h]; ring⟩
      obtain ⟨n', rfl⟩ := hqp.dvd_of_dvd_pow h1
      have h3 : (q : ℤ) * n' ^ 2 = m ^ 2 + a * q * d' ^ 2 := by
        apply mul_left_cancel₀ hq0
        linear_combination h
      have h4 : (q : ℤ) ∣ m ^ 2 := ⟨n' ^ 2 - a * d' ^ 2, by linear_combination -h3⟩
      obtain ⟨m', rfl⟩ := hqp.dvd_of_dvd_pow h4
      have h6 : n' ^ 2 = q * m' ^ 2 + a * d' ^ 2 := by
        apply mul_left_cancel₀ hq0
        linear_combination h3
      have hlt : d'.natAbs ≤ N := by
        rw [Int.natAbs_mul, Int.natAbs_natCast] at hd
        have h2 : 2 * d'.natAbs ≤ q * d'.natAbs := Nat.mul_le_mul_right _ hq.two_le
        have hpos : 0 < d'.natAbs := Int.natAbs_pos.mpr hd'ne
        omega
      exact hd'ne (ih m' n' d' hlt h6)
    · apply ha
      have hdz : ((d : ℤ) : ZMod q) ≠ 0 := fun h0 =>
        hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd d q).mp h0)
      have hz : ((n : ℤ) : ZMod q) ^ 2 = (a : ZMod q) * ((d : ℤ) : ZMod q) ^ 2 := by
        have h' := congrArg (Int.cast : ℤ → ZMod q) h
        simpa using h'
      refine ⟨((n : ℤ) : ZMod q) * ((d : ℤ) : ZMod q)⁻¹, ?_⟩
      rw [mul_pow, inv_pow, hz, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hdz), mul_one]

end OMA.Aux84152

theorem OMA.solution : type_of% @OMA.S_mo_84152.main := by
  intro q a hq ha
  have key : ¬ ∃ x y : ℚ, y ^ 2 = q * x ^ 2 + a := by
    rintro ⟨x, y, hxy⟩
    have e1 : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    have e2 : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have hQ : ((y.num : ℚ) * (x.den : ℚ)) ^ 2
        = (q : ℚ) * ((x.num : ℚ) * (y.den : ℚ)) ^ 2
          + (a : ℚ) * ((x.den : ℚ) * (y.den : ℚ)) ^ 2 := by
      rw [e1, e2]
      linear_combination ((x.den : ℚ) * (y.den : ℚ)) ^ 2 * hxy
    have hZ : (y.num * (x.den : ℤ)) ^ 2
        = (q : ℤ) * (x.num * (y.den : ℤ)) ^ 2 + a * ((x.den : ℤ) * (y.den : ℤ)) ^ 2 := by
      exact_mod_cast hQ
    have h0 := OMA.Aux84152.desc q a hq ha _ _ _ _ le_rfl hZ
    have hx : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hy : (y.den : ℤ) ≠ 0 := by exact_mod_cast y.den_ne_zero
    exact mul_ne_zero hx hy h0
  refine ⟨key, ?_⟩
  rintro ⟨x, y, h⟩
  exact key ⟨x ^ 2, y, by rw [h]; ring⟩
