import OMAStatements.S_mo_385925
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  intro k L _ _ _ hnil
  intro D
  have hD : D = Submodule.span k (Set.range fun p : L × L => ⁅p.1, p.2⁆) := rfl
  obtain ⟨s, hs⟩ := D.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr D.mkQ_surjective)
  have hs' : ∀ q, D.mkQ (s q) = q := fun q => by
    have h := congrArg (fun f => f q) hs
    simpa using h
  have hmem : ∀ x, x - s (D.mkQ x) ∈ D := by
    intro x
    have h : D.mkQ (x - s (D.mkQ x)) = 0 := by rw [map_sub, hs', sub_self]
    exact (Submodule.Quotient.mk_eq_zero D).mp h
  have hc : ∀ z : L, ∀ d ∈ D, ⁅z, d⁆ = 0 := by
    intro z d hd
    have hle : D ≤ LinearMap.ker (LieAlgebra.ad k L z) := by
      rw [hD]
      apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      simp [hnil]
    have h := hle hd
    simpa using h
  let f : L →ₗ[k] ((L ⧸ D) × D) :=
    D.mkQ.prod (LinearMap.codRestrict D (LinearMap.id - s.comp D.mkQ)
      (fun x => by simpa using hmem x))
  let g : ((L ⧸ D) × D) →ₗ[k] L := s.coprod D.subtype
  have hgf : ∀ x, g (f x) = x := by
    intro x
    simp [f, g]
  have hg : ∀ (q : L ⧸ D) (d : D), g (q, d) = s q + (d : L) := by
    intro q d
    simp [g]
  have hf1 : ∀ x, (f x).1 = D.mkQ x := fun x => rfl
  have hf2 : ∀ x, ((f x).2 : L) = x - s (D.mkQ x) := fun x => rfl
  have hfg : ∀ p, f (g p) = p := by
    rintro ⟨q, d⟩
    have hd : D.mkQ (d : L) = 0 := (Submodule.Quotient.mk_eq_zero D).mpr d.2
    ext
    · rw [hf1, hg, map_add, hs', hd, add_zero]
    · rw [hf2, hg, map_add, hs', hd, add_zero]
      simp
  let e : L ≃ₗ[k] ((L ⧸ D) × D) :=
    LinearEquiv.ofLinear f g (LinearMap.ext hfg) (LinearMap.ext hgf)
  refine ⟨s, e, hs', fun x => rfl, ?_⟩
  intro x y
  have hxy : ⁅x, y⁆ ∈ D := by
    rw [hD]
    exact Submodule.subset_span ⟨(x, y), rfl⟩
  have hq : D.mkQ ⁅x, y⁆ = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hxy
  constructor
  · exact hq
  · show ⁅x, y⁆ - s (D.mkQ ⁅x, y⁆) = ⁅s (D.mkQ x), s (D.mkQ y)⁆
    rw [hq, map_zero, sub_zero]
    have hx := hmem x
    have hy := hmem y
    obtain ⟨dx, hdx⟩ : ∃ dx, dx = x - s (D.mkQ x) := ⟨_, rfl⟩
    obtain ⟨dy, hdy⟩ : ∃ dy, dy = y - s (D.mkQ y) := ⟨_, rfl⟩
    rw [← hdx] at hx
    rw [← hdy] at hy
    have e1 : s (D.mkQ x) = x - dx := by rw [hdx]; abel
    have e2 : s (D.mkQ y) = y - dy := by rw [hdy]; abel
    have hdxy : ⁅dx, y⁆ = 0 := by rw [← lie_skew, hc y dx hx, neg_zero]
    rw [e1, e2, sub_lie, lie_sub, lie_sub, hc x dy hy, hc dx dy hy, hdxy]
    abel
