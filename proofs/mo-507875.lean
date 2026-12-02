import OMAStatements.S_mo_507875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507875.main := by
  intro n a b c d x y hdet hx hy
  have key : ∀ σ : Equiv.Perm (Fin n),
      ∏ i, (OMA.S_mo_507875.mob a b c d (x i) - OMA.S_mo_507875.mob a b c d (y (σ i)))
        = (∏ i, (x i - y (σ i))) * ((∏ i, (c * x i + d)) * (∏ i, (c * y i + d)))⁻¹ := by
    intro σ
    have hy' : ∏ i, (c * y i + d) = ∏ i, (c * y (σ i) + d) :=
      (Equiv.prod_comp σ (fun i => c * y i + d)).symm
    rw [hy', ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i _
    unfold OMA.S_mo_507875.mob
    have h1 := hx i
    have h2 := hy (σ i)
    rw [div_sub_div _ _ h1 h2, div_eq_mul_inv]
    congr 1
    linear_combination (x i - y (σ i)) * hdet
  have hK : ((∏ i, (c * x i + d)) * (∏ i, (c * y i + d)))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    apply mul_ne_zero
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => hy i)
  have hsum : (∑ σ : Equiv.Perm (Fin n),
      ∏ i, (OMA.S_mo_507875.mob a b c d (x i) - OMA.S_mo_507875.mob a b c d (y (σ i))))
      = (∑ σ : Equiv.Perm (Fin n), ∏ i, (x i - y (σ i))) *
        ((∏ i, (c * x i + d)) * (∏ i, (c * y i + d)))⁻¹ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun σ _ => key σ)
  show (∑ σ : Equiv.Perm (Fin n),
      ∏ i, (OMA.S_mo_507875.mob a b c d (x i) - OMA.S_mo_507875.mob a b c d (y (σ i)))) = 0 ↔
      (∑ σ : Equiv.Perm (Fin n), ∏ i, (x i - y (σ i))) = 0
  rw [hsum]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_right hK
  · intro h
    rw [h, zero_mul]
