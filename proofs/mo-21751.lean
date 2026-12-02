import OMAStatements.S_mo_21751
import Mathlib

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro hinj
  have key : ∀ (f g : ℂ ⊗[ℝ] ℂ →+* ℂ), RingHom.ker f = RingHom.ker g := by
    intro f g
    have h := @hinj ⟨RingHom.ker f, RingHom.ker_isPrime f⟩ ⟨RingHom.ker g, RingHom.ker_isPrime g⟩
      (Subsingleton.elim _ _)
    exact congrArg PrimeSpectrum.asIdeal h
  have hk := key (Algebra.TensorProduct.lmul' ℝ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ).toRingHom
    ((Algebra.TensorProduct.lmul' ℝ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ).comp
      (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) (Complex.conjAe : ℂ →ₐ[ℝ] ℂ))).toRingHom
  have ht : (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) ∈
      RingHom.ker (Algebra.TensorProduct.lmul' ℝ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ).toRingHom := by
    rw [RingHom.mem_ker]
    simp
  rw [hk, RingHom.mem_ker] at ht
  simp at ht
