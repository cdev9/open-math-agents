import OMAStatements.S_mo_334247
import Mathlib

open MvPolynomial

namespace OMA.Aux334247

open OMA.S_mo_334247

variable {k : Type} [Field k]

lemma wdeg_single0 : wdeg (Finsupp.single (0 : Fin 2) 1) = 1 := by
  simp [wdeg]

lemma wdeg_single1 : wdeg (Finsupp.single (1 : Fin 2) 1) = -1 := by
  simp [wdeg]

lemma lead_self (i : Fin 2) (d : ℤ) (hd : wdeg (Finsupp.single i 1) = d) (c : k) (hc : c ≠ 0) :
    IsLead (monomial (Finsupp.single i 1) c) (monomial (Finsupp.single i 1) c) d := by
  classical
  unfold IsLead
  refine ⟨?_, ?_, ?_⟩
  · exact (monomial_eq_zero).not.mpr hc
  · intro s hs
    rw [support_monomial, if_neg hc, Finset.mem_singleton] at hs
    rw [hs]
    exact hd
  · intro s hs
    rw [sub_self, support_zero] at hs
    exact absurd hs (Finset.notMem_empty s)

end OMA.Aux334247

theorem OMA.solution : type_of% @OMA.S_mo_334247.main := by
  intro k _ _
  have a1 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) k) = 1 := pderiv_X_self 0
  have a2 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) k) = 1 := pderiv_X_self 1
  have a3 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) k) = 0 := pderiv_X_of_ne (by decide)
  have a4 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) k) = 0 := pderiv_X_of_ne (by decide)
  have hlead0 : OMA.S_mo_334247.IsLead (X 0 : MvPolynomial (Fin 2) k) (X 0) 1 :=
    OMA.Aux334247.lead_self 0 1 OMA.Aux334247.wdeg_single0 1 one_ne_zero
  have hlead1 : OMA.S_mo_334247.IsLead (X 1 : MvPolynomial (Fin 2) k) (X 1) (-1) :=
    OMA.Aux334247.lead_self 1 (-1) OMA.Aux334247.wdeg_single1 1 one_ne_zero
  have eneg : (monomial (Finsupp.single (0 : Fin 2) 1) (-1 : k))
      = -(X 0 : MvPolynomial (Fin 2) k) := map_neg _ _
  have hleadn0 : OMA.S_mo_334247.IsLead (-X 0 : MvPolynomial (Fin 2) k) (-X 0) 1 := by
    have h0 := OMA.Aux334247.lead_self (k := k) 0 1 OMA.Aux334247.wdeg_single0 (-1)
      (neg_ne_zero.mpr one_ne_zero)
    rw [eneg] at h0
    exact h0
  have hmon0 : OMA.S_mo_334247.IsMonomial (X 0 : MvPolynomial (Fin 2) k) := by
    unfold OMA.S_mo_334247.IsMonomial
    exact ⟨Finsupp.single 0 1, 1, one_ne_zero, rfl⟩
  have hmon1 : OMA.S_mo_334247.IsMonomial (X 1 : MvPolynomial (Fin 2) k) := by
    unfold OMA.S_mo_334247.IsMonomial
    exact ⟨Finsupp.single 1 1, 1, one_ne_zero, rfl⟩
  have hmonn0 : OMA.S_mo_334247.IsMonomial (-X 0 : MvPolynomial (Fin 2) k) := by
    unfold OMA.S_mo_334247.IsMonomial
    exact ⟨Finsupp.single 0 1, -1, neg_ne_zero.mpr one_ne_zero, eneg.symm⟩
  constructor
  · refine ⟨X 0, X 1 - X 0, X 0, -X 0, 1, 1, ?_, ?_, hlead0, ?_, hmon0, hmonn0,
      add_neg_cancel _⟩
    · unfold OMA.S_mo_334247.IsKeller
      refine ⟨1, one_ne_zero, ?_⟩
      rw [map_sub, map_sub, a1, a2, a3, a4]
      simp
    · intro h
      have hq : (X 1 - X 0 : MvPolynomial (Fin 2) k) = X 1 := (Prod.mk.inj h).2
      exact X_ne_zero (R := k) (0 : Fin 2) (sub_eq_self.mp hq)
    · unfold OMA.S_mo_334247.IsLead
      refine ⟨neg_ne_zero.mpr (X_ne_zero (0 : Fin 2)), ?_, ?_⟩
      · intro s hs
        rw [support_neg, support_X, Finset.mem_singleton] at hs
        rw [hs]
        exact OMA.Aux334247.wdeg_single0
      · intro s hs
        have e : (X 1 - X 0 : MvPolynomial (Fin 2) k) - (-X 0) = X 1 := by ring
        rw [e, support_X, Finset.mem_singleton] at hs
        rw [hs, OMA.Aux334247.wdeg_single1]
        norm_num
  · refine ⟨X 1, -X 0, X 1, -X 0, -1, 1, ?_, ?_, hlead1, hleadn0, hmon1, hmonn0, by norm_num⟩
    · unfold OMA.S_mo_334247.IsKeller
      refine ⟨1, one_ne_zero, ?_⟩
      rw [map_neg, map_neg, a1, a2, a3, a4]
      simp
    · intro h
      have hp : (X 1 : MvPolynomial (Fin 2) k) = X 0 := (Prod.mk.inj h).1
      have h01 := X_injective hp
      exact absurd h01 (by decide)
