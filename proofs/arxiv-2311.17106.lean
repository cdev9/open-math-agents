import OMAStatements.S_arxiv_2311_17106
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17106.main := by
  intro e m he hm a b c d hb0 hbe hd0 hdm
  have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have he' : (0 : ℤ) < (e : ℤ) := by exact_mod_cast he
  have hdiv : (m : ℤ) * (a / (m : ℤ)) + a % (m : ℤ) = a := Int.mul_ediv_add_emod a m
  constructor
  · rintro ⟨h1, h2⟩
    unfold OMA.S_arxiv_2311_17106.qme at h1
    unfold OMA.S_arxiv_2311_17106.rme at h2
    rw [← h1, ← h2]
    linear_combination (-(e : ℤ)) * hdiv
  · intro hcop h
    unfold OMA.S_arxiv_2311_17106.qme OMA.S_arxiv_2311_17106.rme
    have h1 : (e : ℤ) * (a - d) = (m : ℤ) * (c - b) := by linear_combination h
    have hdvd : (m : ℤ) ∣ (e : ℤ) * (a - d) := ⟨c - b, h1⟩
    have hcop' : IsCoprime (m : ℤ) (e : ℤ) := by
      exact_mod_cast (Nat.isCoprime_iff_coprime.mpr hcop.symm)
    have hdvd2 : (m : ℤ) ∣ a - d := hcop'.dvd_of_dvd_mul_left hdvd
    have hmod : a % (m : ℤ) = d := by
      have h3 : a % (m : ℤ) = d % (m : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd2)
      rw [h3]
      exact Int.emod_eq_of_lt hd0 hdm
    refine ⟨?_, hmod⟩
    rw [hmod] at hdiv
    have h4 : (m : ℤ) * ((e : ℤ) * (a / (m : ℤ)) + b - c) = 0 := by
      linear_combination h1 + (e : ℤ) * hdiv
    have h5 : (e : ℤ) * (a / (m : ℤ)) + b - c = 0 := by
      rcases mul_eq_zero.mp h4 with h6 | h6
      · exact absurd h6 (ne_of_gt hm')
      · exact h6
    linarith
