import OMAStatements.S_mo_324776
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_324776.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  refine ⟨?_, ?_⟩
  · intro x
    unfold OMA.S_mo_324776.HasMu
    have h : (fun d : ℕ => (((PowerSeries.trunc d) '' {x}).ncard : ℝ) / (p : ℝ) ^ d)
        = fun d : ℕ => ((p:ℝ)⁻¹)^d := by
      funext d
      rw [Set.image_singleton, Set.ncard_singleton, inv_pow]
      simp
    rw [h]
    apply tendsto_pow_atTop_nhds_zero_of_lt_one
    · positivity
    · exact inv_lt_one_of_one_lt₀ hp1
  · have hfin : ∀ d : ℕ, (Polynomial.degreeLT (ZMod p) d : Set (Polynomial (ZMod p))).Finite := by
      intro d
      have hf : Finite (Polynomial.degreeLT (ZMod p) d) :=
        Finite.of_equiv _ (Polynomial.degreeLTEquiv (ZMod p) d).symm.toEquiv
      exact Set.finite_coe_iff.mp hf
    have hcard : ∀ d : ℕ,
        (Polynomial.degreeLT (ZMod p) d : Set (Polynomial (ZMod p))).ncard = p ^ d := by
      intro d
      rw [← Nat.card_coe_set_eq]
      show Nat.card (Polynomial.degreeLT (ZMod p) d) = p ^ d
      rw [Nat.card_congr (Polynomial.degreeLTEquiv (ZMod p) d).toEquiv]
      simp [Nat.card_eq_fintype_card, ZMod.card]
    refine ⟨⋃ e : ℕ, (fun q : Polynomial (ZMod p) => (q : PowerSeries (ZMod p))) ''
        (Polynomial.degreeLT (ZMod p) e : Set (Polynomial (ZMod p))), ?_, ?_⟩
    · exact Set.countable_iUnion fun d => ((hfin d).image _).countable
    · unfold OMA.S_mo_324776.HasMu
      have key : ∀ d : ℕ, ((PowerSeries.trunc d) ''
          (⋃ e : ℕ, (fun q : Polynomial (ZMod p) => (q : PowerSeries (ZMod p))) ''
            (Polynomial.degreeLT (ZMod p) e : Set (Polynomial (ZMod p)))))
          = (Polynomial.degreeLT (ZMod p) d : Set (Polynomial (ZMod p))) := by
        intro d
        ext q
        simp only [Set.mem_image, Set.mem_iUnion, SetLike.mem_coe, Polynomial.mem_degreeLT]
        constructor
        · rintro ⟨_, ⟨e, r, _, rfl⟩, rfl⟩
          exact PowerSeries.degree_trunc_lt _ _
        · intro hq
          refine ⟨(q : PowerSeries (ZMod p)), ⟨d, q, hq, rfl⟩, ?_⟩
          rcases eq_or_ne q 0 with rfl | hq0
          · ext n
            simp [PowerSeries.coeff_trunc]
          · exact PowerSeries.trunc_coe_eq_self ((Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hq)
      have h : (fun d : ℕ => (((PowerSeries.trunc d) ''
          (⋃ e : ℕ, (fun q : Polynomial (ZMod p) => (q : PowerSeries (ZMod p))) ''
            (Polynomial.degreeLT (ZMod p) e : Set (Polynomial (ZMod p))))).ncard : ℝ) / (p : ℝ) ^ d)
          = fun _ => (1:ℝ) := by
        funext d
        rw [key d, hcard d]
        push_cast
        exact div_self (by positivity)
      rw [h]
      exact tendsto_const_nhds
