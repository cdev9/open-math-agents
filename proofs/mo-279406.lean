import OMAStatements.S_mo_279406
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279406.main := by
  intro n hn
  constructor
  · refine ⟨(⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3,
        MvPolynomial.X 4⟩ : WeierstrassCurve (MvPolynomial (Fin 5) ℤ)).Φ n,
      (⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3,
        MvPolynomial.X 4⟩ : WeierstrassCurve (MvPolynomial (Fin 5) ℤ)).ΨSq n, ?_⟩
    intro K _ W
    have hmap : (⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3,
        MvPolynomial.X 4⟩ : WeierstrassCurve (MvPolynomial (Fin 5) ℤ)).map
          (MvPolynomial.eval₂Hom (Int.castRingHom K) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]) = W := by
      ext <;> simp [WeierstrassCurve.map]
    constructor
    · rw [← WeierstrassCurve.map_Φ, hmap]
    · rw [← WeierstrassCurve.map_ΨSq, hmap]
  · intro K _ W
    refine ⟨?_, ?_, ?_⟩
    · rw [WeierstrassCurve.natDegree_Φ]
      simp
    · exact WeierstrassCurve.leadingCoeff_Φ W n
    · intro h
      have h' : ((n : ℤ) : K) ≠ 0 := by exact_mod_cast h
      constructor
      · rw [WeierstrassCurve.natDegree_ΨSq W h']
        simp
      · rw [WeierstrassCurve.leadingCoeff_ΨSq W h']
        simp
