import OMAStatements.S_arxiv_1904_13284
import Mathlib

universe u

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_13284.main := by
  intro A _
  have hx : (Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ 2}) X) *
      (Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ 2}) X) = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]
    exact Ideal.subset_span rfl
  have hε : (DualNumber.eps : DualNumber A) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  let f : DualNumber A →ₐ[A] (A[X] ⧸ Ideal.span {(X : A[X]) ^ 2}) :=
    DualNumber.lift ⟨(Algebra.ofId A (A[X] ⧸ Ideal.span {(X : A[X]) ^ 2}),
      Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ 2}) X), hx, fun a => Commute.all _ _⟩
  let g : (A[X] ⧸ Ideal.span {(X : A[X]) ^ 2}) →ₐ[A] DualNumber A :=
    Ideal.Quotient.liftₐ (Ideal.span {(X : A[X]) ^ 2})
      (Polynomial.aeval (DualNumber.eps : DualNumber A)) (by
        intro a ha
        rw [Ideal.mem_span_singleton] at ha
        obtain ⟨c, rfl⟩ := ha
        rw [map_mul, map_pow, Polynomial.aeval_X, pow_two, hε, zero_mul])
  have hg : g.comp (Ideal.Quotient.mkₐ A (Ideal.span {(X : A[X]) ^ 2})) =
      Polynomial.aeval (DualNumber.eps : DualNumber A) := Ideal.Quotient.liftₐ_comp _ _ _
  have hgX : g (Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ 2}) X) = DualNumber.eps := by
    have h := AlgHom.congr_fun hg X
    rw [AlgHom.comp_apply, Polynomial.aeval_X] at h
    exact h
  have hf : f DualNumber.eps = Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ 2}) X :=
    DualNumber.lift_apply_eps _
  have hfg : f.comp g = AlgHom.id A _ := by
    apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    show f (g (Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ 2}) X)) =
      Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ 2}) X
    rw [hgX, hf]
  have hgf : g.comp f = AlgHom.id A _ := by
    apply DualNumber.algHom_ext
    show g (f DualNumber.eps) = DualNumber.eps
    rw [hf, hgX]
  exact ⟨(AlgEquiv.ofAlgHom f g hfg hgf).toRingEquiv⟩
