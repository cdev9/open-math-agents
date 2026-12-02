import OMAStatements.S_mo_278914
import Mathlib

open OMA.S_mo_278914 in
theorem OMA.solution : type_of% @OMA.S_mo_278914.main := by
  intro X _
  constructor
  · rintro ⟨⟨x0, _⟩, hpre⟩
    refine ⟨⟨x0⟩, ?_⟩
    intro g
    have hc1 : Continuous (fun x => (g x).1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp g.continuous)
    have hc2 : Continuous (fun x => (g x).1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp g.continuous)
    have hU : IsOpen {x | (g x).1.1} := continuous_Prop.mp hc1
    have hV : IsOpen {x | (g x).1.2} := continuous_Prop.mp hc2
    by_cases hUe : ∃ x, (g x).1.1
    · by_cases hVe : ∃ y, (g y).1.2
      · exfalso
        obtain ⟨x, hx⟩ := hUe
        obtain ⟨y, hy⟩ := hVe
        obtain ⟨z, -, hz1, hz2⟩ := hpre _ _ hU hV ⟨x, Set.mem_univ x, hx⟩ ⟨y, Set.mem_univ y, hy⟩
        exact (g z).2 ⟨hz1, hz2⟩
      · left
        refine ⟨⟨fun x => (g x).1.1, hc1⟩, ?_⟩
        refine ContinuousMap.ext fun x => Subtype.ext (Prod.ext rfl ?_)
        show False = (g x).1.2
        exact propext ⟨False.elim, fun h => hVe ⟨x, h⟩⟩
    · right
      refine ⟨⟨fun x => (g x).1.2, hc2⟩, ?_⟩
      refine ContinuousMap.ext fun x => Subtype.ext (Prod.ext ?_ rfl)
      show False = (g x).1.1
      exact propext ⟨False.elim, fun h => hUe ⟨x, h⟩⟩
  · rintro ⟨⟨x0⟩, h⟩
    refine ⟨⟨x0, Set.mem_univ x0⟩, ?_⟩
    rintro u v hu hv ⟨x, -, hx⟩ ⟨y, -, hy⟩
    by_contra hcon
    have hdisj : ∀ z, ¬ (z ∈ u ∧ z ∈ v) :=
      fun z hz => hcon ⟨z, Set.mem_univ z, hz.1, hz.2⟩
    let g : C(X, Fork) := ⟨fun z => ⟨(z ∈ u, z ∈ v), hdisj z⟩,
      Continuous.subtype_mk
        ((isOpen_iff_continuous_mem.mp hu).prodMk (isOpen_iff_continuous_mem.mp hv)) _⟩
    rcases h g with ⟨f, hf⟩ | ⟨f, hf⟩
    · have h1 : False = (y ∈ v) := congrArg (fun k : C(X, Fork) => (k y).1.2) hf
      exact h1.mpr hy
    · have h1 : False = (x ∈ u) := congrArg (fun k : C(X, Fork) => (k x).1.1) hf
      exact h1.mpr hx
