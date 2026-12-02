import OMAStatements.S_mo_476756
import Mathlib

namespace OMA.Aux476756

open Polynomial OMA.S_mo_476756

variable {K : Type} [Field K]

lemma deg_le (S : Finset K) : (polynomial S).natDegree ≤ S.card := by
  unfold polynomial
  refine (natDegree_prod_le _ _).trans ?_
  have h : ∀ a ∈ S, (X - C a : K[X]).natDegree = 1 := fun a _ => natDegree_X_sub_C a
  rw [Finset.sum_congr rfl h]
  simp

lemma eval_poly (S : Finset K) (a : K) : (polynomial S).eval a = ∏ b ∈ S, (a - b) := by
  unfold polynomial
  rw [eval_prod]
  simp

lemma poly_ne_zero (S : Finset K) : polynomial S ≠ 0 :=
  (monic_prod_of_monic S (fun a => X - C a) (fun a _ => monic_X_sub_C a)).ne_zero

end OMA.Aux476756

open Polynomial OMA.S_mo_476756 OMA.Aux476756 in
theorem OMA.solution : type_of% @OMA.S_mo_476756.main := by
  intro K _ n S hcard hS hdet
  classical
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hq : ∑ j, C (v j) * polynomial (S j) = 0 := by
    ext i
    rw [finsetSum_coeff, coeff_zero]
    by_cases hi : i ≤ n
    · have h1 : ∑ j, (polynomial (S j)).coeff i * v j = 0 := by
        have h2 := congrFun hMv ⟨i, by omega⟩
        simpa [Matrix.mulVec, dotProduct] using h2
      have h3 : ∑ j, (C (v j) * polynomial (S j)).coeff i
          = ∑ j, (polynomial (S j)).coeff i * v j :=
        Finset.sum_congr rfl (fun j _ => by rw [coeff_C_mul, mul_comm])
      rw [h3]
      exact h1
    · apply Finset.sum_eq_zero
      intro j _
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt ((deg_le (S j)).trans (hcard j).le) (by omega)), mul_zero]
  have hne : (Finset.univ.filter (fun j => v j ≠ 0)).Nonempty := by
    by_contra hemp
    apply hv
    funext j
    by_contra hj
    exact hemp ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j, hjmem, hjmax⟩ := Finset.exists_max_image _ (fun j : Fin (n + 1) => j) hne
  have hvj : v j ≠ 0 := (Finset.mem_filter.mp hjmem).2
  have hgt : ∀ k, j < k → v k = 0 := by
    intro k hk
    by_contra hk0
    have h1 := hjmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩)
    exact absurd hk (not_lt.mpr h1)
  by_cases hj0 : j = 0
  · subst hj0
    rw [Finset.sum_eq_single (0 : Fin (n + 1))
      (fun k _ hk => by rw [hgt k (Fin.pos_iff_ne_zero.mpr hk), C_0, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)] at hq
    rcases mul_eq_zero.mp hq with h | h
    · exact hvj (C_eq_zero.mp h)
    · exact poly_ne_zero _ h
  · obtain ⟨a, haS, hai⟩ := hS j hj0
    have he := congrArg (Polynomial.eval a) hq
    rw [eval_finset_sum, eval_zero] at he
    rw [Finset.sum_eq_single j
      (fun k _ hk => by
        rcases lt_or_gt_of_ne hk with h | h
        · rw [eval_mul, eval_poly, Finset.prod_eq_zero (hai k h) (sub_self a), mul_zero]
        · rw [hgt k h, C_0, zero_mul, eval_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at he
    rw [eval_mul, eval_C, eval_poly] at he
    rcases mul_eq_zero.mp he with h | h
    · exact hvj h
    · rw [Finset.prod_eq_zero_iff] at h
      obtain ⟨b, hb, hab⟩ := h
      apply haS
      rw [sub_eq_zero.mp hab]
      exact hb
