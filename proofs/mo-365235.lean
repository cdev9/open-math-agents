import OMAStatements.S_mo_365235
import Mathlib

namespace OMA.Aux365235
open Finset

lemma key {k : Type*} [Field k] {ι : Type*} [HasAntidiagonal (ι →₀ ℕ)]
    (c : Multiplicative (ι →₀ ℕ) →* k) (e : (ι →₀ ℕ) ≃+ (ι →₀ ℕ)) (F G : (ι →₀ ℕ) → k)
    (hF : ∀ a, c (Multiplicative.ofAdd a) * F a = c (Multiplicative.ofAdd (e a)) * F (e a))
    (hG : ∀ a, c (Multiplicative.ofAdd a) * G a = c (Multiplicative.ofAdd (e a)) * G (e a))
    (a : ι →₀ ℕ) :
    c (Multiplicative.ofAdd a) * ∑ x ∈ antidiagonal a, F x.1 * G x.2
      = c (Multiplicative.ofAdd (e a)) * ∑ x ∈ antidiagonal (e a), F x.1 * G x.2 := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_nbij' (fun x => (e x.1, e x.2)) (fun y => (e.symm y.1, e.symm y.2))
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← map_add, hx]
  · intro y hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
    rw [← map_add, hy]
    simp
  · intro x hx
    simp
  · intro y hy
    simp
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 : c (Multiplicative.ofAdd a) = c (Multiplicative.ofAdd x.1) * c (Multiplicative.ofAdd x.2) := by
      rw [← hx, ofAdd_add, map_mul]
    have h2 : c (Multiplicative.ofAdd (e a))
        = c (Multiplicative.ofAdd (e x.1)) * c (Multiplicative.ofAdd (e x.2)) := by
      rw [← hx, map_add, ofAdd_add, map_mul]
    rw [h1, h2]
    calc c (Multiplicative.ofAdd x.1) * c (Multiplicative.ofAdd x.2) * (F x.1 * G x.2)
        = (c (Multiplicative.ofAdd x.1) * F x.1) * (c (Multiplicative.ofAdd x.2) * G x.2) := by ring
      _ = (c (Multiplicative.ofAdd (e x.1)) * F (e x.1))
          * (c (Multiplicative.ofAdd (e x.2)) * G (e x.2)) := by rw [hF, hG]
      _ = _ := by ring

lemma const {k : Type*} [Field k] {ι : Type*}
    (c : Multiplicative (ι →₀ ℕ) →* k) (e : (ι →₀ ℕ) ≃+ (ι →₀ ℕ)) (F : (ι →₀ ℕ) → k)
    (hF : ∀ a, a ≠ 0 → F a = 0) (a : ι →₀ ℕ) :
    c (Multiplicative.ofAdd a) * F a = c (Multiplicative.ofAdd (e a)) * F (e a) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have h : e a ≠ 0 := by
      intro h0
      exact ha (by simpa using h0)
    rw [hF a ha, hF (e a) h, mul_zero, mul_zero]

end OMA.Aux365235

theorem OMA.solution : type_of% @OMA.S_mo_365235.main := by
  intro k _ ι c E
  classical
  constructor
  · refine ⟨{ carrier := {f | ∀ e ∈ E, ∀ a : ι →₀ ℕ, c (Multiplicative.ofAdd a) * MvPolynomial.coeff a f
                = c (Multiplicative.ofAdd (e a)) * MvPolynomial.coeff (e a) f}
              mul_mem' := ?_, one_mem' := ?_, add_mem' := ?_, zero_mem' := ?_,
              algebraMap_mem' := ?_ }, ?_⟩
    · intro f g hf hg e he a
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      exact OMA.Aux365235.key c e _ _ (hf e he) (hg e he) a
    · intro e he a
      refine OMA.Aux365235.const c e (fun a => MvPolynomial.coeff a (1 : MvPolynomial ι k)) ?_ a
      intro b hb
      simp [MvPolynomial.coeff_one, hb, Ne.symm hb]
    · intro f g hf hg e he a
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, mul_add, mul_add, hf e he a, hg e he a]
    · intro e he a
      simp
    · intro r e he a
      refine OMA.Aux365235.const c e (fun a => MvPolynomial.coeff a (algebraMap k (MvPolynomial ι k) r)) ?_ a
      intro b hb
      simp [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, hb, Ne.symm hb]
    · intro f
      rfl
  · refine ⟨{ carrier := {f | ∀ e ∈ E, ∀ a : ι →₀ ℕ, c (Multiplicative.ofAdd a) * MvPowerSeries.coeff a f
                = c (Multiplicative.ofAdd (e a)) * MvPowerSeries.coeff (e a) f}
              mul_mem' := ?_, one_mem' := ?_, add_mem' := ?_, zero_mem' := ?_,
              algebraMap_mem' := ?_ }, ?_⟩
    · intro f g hf hg e he a
      rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      exact OMA.Aux365235.key c e _ _ (hf e he) (hg e he) a
    · intro e he a
      refine OMA.Aux365235.const c e (fun a => MvPowerSeries.coeff a (1 : MvPowerSeries ι k)) ?_ a
      intro b hb
      simp [MvPowerSeries.coeff_one, hb, Ne.symm hb]
    · intro f g hf hg e he a
      rw [map_add, map_add, mul_add, mul_add, hf e he a, hg e he a]
    · intro e he a
      simp
    · intro r e he a
      refine OMA.Aux365235.const c e (fun a => MvPowerSeries.coeff a (algebraMap k (MvPowerSeries ι k) r)) ?_ a
      intro b hb
      simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C, hb, Ne.symm hb]
    · intro f
      rfl
