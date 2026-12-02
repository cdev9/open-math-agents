import OMAStatements.S_mo_304199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304199.main := by
  intro R _ _ V p ℓ hp hcop hmem
  have hℓ : ℓ ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_right] at hcop
    exact hp.one_lt.ne' hcop
  have hkill : ∀ x : R ⧸ V.toAddSubgroup, ℓ • x = 0 := by
    intro x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective V.toAddSubgroup x
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, nsmul_eq_mul]
    exact V.mul_mem_right r hmem
  haveI hfgR : AddGroup.FG R := Module.Finite.iff_addGroup_fg.mp inferInstance
  haveI hfgQ : AddGroup.FG (R ⧸ V.toAddSubgroup) :=
    AddGroup.fg_of_surjective (QuotientAddGroup.mk'_surjective V.toAddSubgroup)
  haveI hfin : Finite (R ⧸ V.toAddSubgroup) := by
    apply AddCommGroup.finite_of_fg_isAddTorsion
    intro x
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨ℓ, Nat.pos_of_ne_zero hℓ, hkill x⟩
  have hidx : V.toAddSubgroup.index = Nat.card (R ⧸ V.toAddSubgroup) := rfl
  rw [hidx]
  refine ⟨Nat.card_pos.ne', ?_⟩
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  haveI := Fact.mk hp
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
  have h1 : p ∣ ℓ := by
    rw [← hx]
    exact addOrderOf_dvd_of_nsmul_eq_zero (hkill x)
  have h2 : p ∣ 1 := by
    have h3 := Nat.dvd_gcd dvd_rfl h1
    rwa [Nat.Coprime.gcd_eq_one hcop] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
