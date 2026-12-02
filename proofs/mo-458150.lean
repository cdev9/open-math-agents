import OMAStatements.S_mo_458150
import Mathlib

namespace OMA.Aux458150

lemma pow_sub_of_eq {R : Type} [CommRing R] (I J : Ideal R)
    (h : I.adicTopology = J.adicTopology) :
    ∃ n : ℕ, ((J ^ n : Ideal R) : Set R) ⊆ (I : Set R) := by
  have h1 : ((I ^ 1 : Ideal R) : Set R) ∈ @nhds R I.adicTopology 0 :=
    I.hasBasis_nhds_zero_adic.mem_of_mem (i := 1) trivial
  rw [h] at h1
  obtain ⟨n, _, hn⟩ := J.hasBasis_nhds_zero_adic.mem_iff.mp h1
  exact ⟨n, by rwa [pow_one] at hn⟩

lemma fa (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ((p : ℕ) : PowerSeries ℤ_[p]) ^ n ∉ Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])} := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_pow, map_natCast]
  exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)

lemma fb (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (PowerSeries.X : PowerSeries ℤ_[p]) ^ n ∉ Ideal.span {((p : ℕ) : PowerSeries ℤ_[p])} := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨f, hf⟩
  have h1 := congrArg (PowerSeries.coeff n) hf
  rw [PowerSeries.coeff_X_pow_self] at h1
  have h2 : PowerSeries.coeff n (((p : ℕ) : PowerSeries ℤ_[p]) * f)
      = (p : ℤ_[p]) * PowerSeries.coeff n f := by
    rw [show ((p : ℕ) : PowerSeries ℤ_[p]) = PowerSeries.C (p : ℤ_[p]) from
      (map_natCast PowerSeries.C p).symm, PowerSeries.coeff_C_mul]
  rw [h2] at h1
  exact PadicInt.p_nonunit (isUnit_iff_exists_inv.mpr ⟨_, h1.symm⟩)

end OMA.Aux458150

theorem OMA.solution : type_of% @OMA.S_mo_458150.main := by
  intro p _
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨n, hn⟩ := OMA.Aux458150.pow_sub_of_eq _ _ h.symm
    exact OMA.Aux458150.fa p n
      (hn (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) n))
  · intro h
    obtain ⟨n, hn⟩ := OMA.Aux458150.pow_sub_of_eq _ _ h
    exact OMA.Aux458150.fb p n (hn (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n))
  · intro h
    obtain ⟨n, hn⟩ := OMA.Aux458150.pow_sub_of_eq _ _ h
    exact OMA.Aux458150.fa p n (hn (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n))
