import OMAStatements.S_mo_143830
import Mathlib

namespace OMA.Aux143830

def evenIm : Subring (ℤ√2) where
  carrier := {z | (2:ℤ) ∣ z.im}
  mul_mem' := by
    intro a b ha hb
    show (2:ℤ) ∣ (a * b).im
    rw [Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)
  one_mem' := by
    show (2:ℤ) ∣ (1 : ℤ√2).im
    rw [Zsqrtd.im_one]
    exact dvd_zero _
  add_mem' := by
    intro a b ha hb
    show (2:ℤ) ∣ (a + b).im
    rw [Zsqrtd.im_add]
    exact dvd_add ha hb
  zero_mem' := by
    show (2:ℤ) ∣ (0 : ℤ√2).im
    rw [Zsqrtd.im_zero]
    exact dvd_zero _
  neg_mem' := by
    intro a ha
    show (2:ℤ) ∣ (-a).im
    rw [Zsqrtd.im_neg]
    exact (dvd_neg).mpr ha

theorem norm_one_even (z : ℤ√2) (hz : Zsqrtd.norm z = 1) : (2:ℤ) ∣ z.im := by
  have hz' : z.re * z.re - 2 * z.im * z.im = 1 := hz
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' z.im
  · exact Dvd.intro k hk.symm
  · exfalso
    obtain ⟨m, hm | hm⟩ := Int.even_or_odd' z.re
    · rw [hk, hm] at hz'
      have h : 4 * (m * m) - 8 * (k * k) - 8 * k - 2 = 1 := by linear_combination hz'
      generalize m * m = a at h
      generalize k * k = b at h
      omega
    · rw [hk, hm] at hz'
      have h : 4 * (m * m) + 4 * m - 8 * (k * k) - 8 * k = 2 := by linear_combination hz'
      generalize m * m = a at h
      generalize k * k = b at h
      omega

end OMA.Aux143830

theorem OMA.solution : type_of% @OMA.S_mo_143830.main := by
  constructor
  · intro htop
    have hle : Subring.closure {z : ℤ√2 | Zsqrtd.norm z = 1} ≤ OMA.Aux143830.evenIm :=
      Subring.closure_le.mpr (fun z hz => OMA.Aux143830.norm_one_even z hz)
    have hmem : (⟨0, 1⟩ : ℤ√2) ∈ Subring.closure {z : ℤ√2 | Zsqrtd.norm z = 1} := by
      rw [htop]
      exact Subring.mem_top _
    have h2 : (2:ℤ) ∣ (1:ℤ) := hle hmem
    omega
  · rw [eq_top_iff]
    intro z _
    have h1 : (⟨2, 1⟩ : ℤ√3) ∈ Subring.closure {z : ℤ√3 | Zsqrtd.norm z = 1} := by
      apply Subring.subset_closure
      show (2:ℤ) * 2 - 3 * 1 * 1 = 1
      norm_num
    have h2 : ((2:ℤ) : ℤ√3) ∈ Subring.closure {z : ℤ√3 | Zsqrtd.norm z = 1} :=
      intCast_mem _ 2
    have hs : (Zsqrtd.sqrtd : ℤ√3) ∈ Subring.closure {z : ℤ√3 | Zsqrtd.norm z = 1} := by
      have e : (Zsqrtd.sqrtd : ℤ√3) = ⟨2, 1⟩ - ((2:ℤ) : ℤ√3) := by
        ext <;> simp
      rw [e]
      exact sub_mem h1 h2
    have hz : z = (z.re : ℤ√3) + Zsqrtd.sqrtd * (z.im : ℤ√3) := by
      ext <;> simp
    rw [hz]
    exact add_mem (intCast_mem _ _) (mul_mem hs (intCast_mem _ _))
