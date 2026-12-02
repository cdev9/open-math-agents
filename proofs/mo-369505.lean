import OMAStatements.S_mo_369505
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  refine ⟨fun p => if p.natDegree = 0 then Polynomial.C ((2 : ℤ) ^ (p.coeff 0).toNat) else 0,
    ?_, ?_, ?_⟩
  · intro p _
    show (if p.natDegree = 0 then Polynomial.C ((2 : ℤ) ^ (p.coeff 0).toNat) else 0)
      ∈ OMA.S_mo_369505.Rplus
    split_ifs with h
    · refine Or.inr ?_
      rw [Polynomial.leadingCoeff_C]
      positivity
    · exact Or.inl rfl
  · simp
  · intro p hp
    show (if (p + 1).natDegree = 0 then Polynomial.C ((2 : ℤ) ^ ((p + 1).coeff 0).toNat) else 0)
      = 2 * (if p.natDegree = 0 then Polynomial.C ((2 : ℤ) ^ (p.coeff 0).toNat) else 0)
    have hdeg : (p + 1).natDegree = p.natDegree := by
      rw [← Polynomial.C_1, Polynomial.natDegree_add_C]
    rw [hdeg]
    split_ifs with h
    · have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h
      have hnn : 0 ≤ p.coeff 0 := by
        rcases hp with hp | hp
        · rw [hp]
          simp
        · rw [hpC, Polynomial.leadingCoeff_C] at hp
          exact hp.le
      have hc : (p + 1).coeff 0 = p.coeff 0 + 1 := by simp
      have h1 : ((1 : ℤ)).toNat = 1 := rfl
      rw [hc, Int.toNat_add hnn (by norm_num), h1]
      simp only [map_pow, map_ofNat]
      ring
    · simp
