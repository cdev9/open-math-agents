import OMAStatements.S_mo_76628
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd1 hd4 hdom hufm
  have hd5 : (5 : ℤ) ≤ (d : ℤ) := by omega
  have hneg : -(d : ℤ) ≤ 0 := by omega
  have h4 : Zsqrtd.norm ((2 : ℤ) : ℤ√(-(d : ℤ))) = 4 := by
    rw [Zsqrtd.norm_intCast]
    norm_num
  have hirr : Irreducible ((2 : ℤ) : ℤ√(-(d : ℤ))) := by
    constructor
    · intro hu
      have h1 := (Zsqrtd.norm_eq_one_iff' hneg _).mpr hu
      rw [h4] at h1
      norm_num at h1
    · intro x y hxy
      have hn := congrArg Zsqrtd.norm hxy
      rw [Zsqrtd.norm_mul, h4] at hn
      have hx0 := Zsqrtd.norm_nonneg hneg x
      have hy0 := Zsqrtd.norm_nonneg hneg y
      have hx2 : x.norm ≠ 2 := by
        intro h2
        rw [Zsqrtd.norm_def] at h2
        have him : x.im = 0 := by
          by_contra hne
          have h1 : 1 ≤ x.im * x.im := by
            rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
          nlinarith [mul_self_nonneg x.re]
        rw [him] at h2
        have hre : x.re * x.re = 2 := by linarith
        have hle : x.re ≤ 1 := by nlinarith
        have hge : -1 ≤ x.re := by nlinarith
        have hcases : x.re = -1 ∨ x.re = 0 ∨ x.re = 1 := by omega
        rcases hcases with h | h | h <;> rw [h] at hre <;> norm_num at hre
      have hy1 : 1 ≤ y.norm := by
        rcases eq_or_lt_of_le hy0 with h | h
        · rw [← h, mul_zero] at hn
          norm_num at hn
        · omega
      have hxle : x.norm ≤ 4 := by nlinarith
      obtain ⟨N, hN⟩ : ∃ N : ℤ, x.norm = N := ⟨_, rfl⟩
      rw [hN] at hn hx0 hxle hx2
      have hNc : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 := by omega
      rcases hNc with h | h | h | h | h
      · rw [h] at hn
        norm_num at hn
      · left
        exact (Zsqrtd.norm_eq_one_iff' hneg x).mp (hN.trans h)
      · exact absurd h hx2
      · rw [h] at hn
        omega
      · right
        rw [h] at hn
        exact (Zsqrtd.norm_eq_one_iff' hneg y).mp (by omega)
  have hprime : Prime ((2 : ℤ) : ℤ√(-(d : ℤ))) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hdvd : ((2 : ℤ) : ℤ√(-(d : ℤ))) ∣ (⟨1, 1⟩ : ℤ√(-(d : ℤ))) * ⟨1, -1⟩ := by
    rw [Zsqrtd.intCast_dvd]
    constructor
    · rw [Zsqrtd.re_mul]
      show (2 : ℤ) ∣ 1 * 1 + -(d : ℤ) * 1 * -1
      omega
    · rw [Zsqrtd.im_mul]
      show (2 : ℤ) ∣ 1 * -1 + 1 * 1
      norm_num
  rcases hprime.dvd_or_dvd hdvd with h | h
  · rw [Zsqrtd.intCast_dvd] at h
    have h1 : (2 : ℤ) ∣ 1 := h.1
    norm_num at h1
  · rw [Zsqrtd.intCast_dvd] at h
    have h1 : (2 : ℤ) ∣ 1 := h.1
    norm_num at h1
