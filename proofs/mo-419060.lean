import OMAStatements.S_mo_419060
import Mathlib

open Matrix Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_419060.main := by
  constructor
  · intro K _ _ n U hU h1
    have hg : Continuous (fun y : K =>
        Matrix.diagonal (fun i : Fin n => 1 + ((i : ℕ) : K) * y)) := by
      apply Continuous.matrix_diagonal
      exact continuous_pi (fun i => continuous_const.add (continuous_const.mul continuous_id))
    have hV1 : (fun y : K => Matrix.diagonal (fun i : Fin n => 1 + ((i : ℕ) : K) * y)) ⁻¹' U
        ∈ nhds (0 : K) := by
      apply hg.continuousAt.preimage_mem_nhds
      apply hU.mem_nhds
      simpa using h1
    have hV2 : ∀ i : Fin n, {y : K | 1 + ((i : ℕ) : K) * y ≠ 0} ∈ nhds (0 : K) := by
      intro i
      have hc : Continuous (fun y : K => 1 + ((i : ℕ) : K) * y) :=
        continuous_const.add (continuous_const.mul continuous_id)
      exact hc.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by simp))
    have hV : ((fun y : K => Matrix.diagonal (fun i : Fin n => 1 + ((i : ℕ) : K) * y)) ⁻¹' U)
        ∩ (⋂ i : Fin n, {y : K | 1 + ((i : ℕ) : K) * y ≠ 0}) ∈ nhds (0 : K) :=
      Filter.inter_mem hV1 (Filter.iInter_mem.mpr hV2)
    have hnb : Filter.NeBot (nhdsWithin (0 : K) {0}ᶜ) := NormedField.nhdsNE_neBot (0 : K)
    have hmem : (((fun y : K => Matrix.diagonal (fun i : Fin n => 1 + ((i : ℕ) : K) * y)) ⁻¹' U)
        ∩ (⋂ i : Fin n, {y : K | 1 + ((i : ℕ) : K) * y ≠ 0})) ∩ ({0}ᶜ : Set K)
        ∈ nhdsWithin (0 : K) {0}ᶜ :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin
    obtain ⟨y, hyV, hy0⟩ := hnb.nonempty_of_mem hmem
    obtain ⟨hyU, hyN⟩ := hyV
    have hy0' : y ≠ 0 := hy0
    refine ⟨fun i => 1 + ((i : ℕ) : K) * y, hyU, ?_, ?_⟩
    · rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => Set.mem_iInter.mp hyN i)
    · rw [Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
      intro i j hij
      have h2 : ((i : ℕ) : K) * y = ((j : ℕ) : K) * y := add_left_cancel hij
      have h3 : ((i : ℕ) : K) = ((j : ℕ) : K) := mul_right_cancel₀ hy0' h2
      exact Fin.ext (Nat.cast_injective h3)
  · intro K _ n hn A hsep
    rw [Matrix.charpoly_fromBlocks_zero₁₂, ← pow_two] at hsep
    have hnu : ¬ IsUnit A.charpoly := by
      intro hu
      have h2 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h2
      omega
    have h3 := (Polynomial.Separable.of_pow hnu (by norm_num) hsep).2
    norm_num at h3
