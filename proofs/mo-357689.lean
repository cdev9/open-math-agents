import OMAStatements.S_mo_357689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357689.main := by
  intro K _ n m d orders points
  obtain ⟨J, hJ⟩ : ∃ J : MvPolynomial (Fin n) K →ₗ[K] (Fin m → K),
      J = OMA.S_mo_357689.jet orders points := ⟨_, rfl⟩
  rw [← hJ]
  obtain ⟨W, hW⟩ : ∃ W : Submodule K (Fin m → K), W = Submodule.span K
      ((fun a : Fin n →₀ ℕ => J (MvPolynomial.monomial a 1)) ''
        {a | a.sum (fun _ e => e) ≤ d}) := ⟨_, rfl⟩
  rw [← hW]
  have key : ∀ p : MvPolynomial (Fin n) K, p.totalDegree ≤ d → J p ∈ W := by
    intro p hp
    rw [MvPolynomial.as_sum p, map_sum]
    apply Submodule.sum_mem
    intro a ha
    have h1 : MvPolynomial.monomial a (MvPolynomial.coeff a p) =
        MvPolynomial.coeff a p • MvPolynomial.monomial a (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [h1, map_smul]
    apply Submodule.smul_mem
    rw [hW]
    apply Submodule.subset_span
    exact ⟨a, le_trans (MvPolynomial.le_totalDegree ha) hp, rfl⟩
  have gen : ∀ w ∈ W, ∃ p : MvPolynomial (Fin n) K, p.totalDegree ≤ d ∧ J p = w := by
    intro w hw
    rw [hW] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨MvPolynomial.monomial a 1, ?_, rfl⟩
      rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
      exact ha
    | zero => exact ⟨0, by simp, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, rfl⟩ := hy
      exact ⟨p + q, le_trans (MvPolynomial.totalDegree_add p q) (max_le hp hq), map_add _ _ _⟩
    | smul c x _ hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨c • p, le_trans (MvPolynomial.totalDegree_smul_le c p) hp, map_smul _ _ _⟩
  constructor
  · intro h
    have htop : W = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨p, hp, rfl⟩ := h v
      exact key p hp
    rw [htop, finrank_top, Module.finrank_fin_fun]
  · intro h values
    have htop : W = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [h, Module.finrank_fin_fun]
    apply gen
    rw [htop]
    exact Submodule.mem_top
