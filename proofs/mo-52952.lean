import OMAStatements.S_mo_52952
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_52952.main := by
  intro d Ω hΩ
  have hb : Bornology.IsBounded (frontier Ω) := hΩ.closure.subset frontier_subset_closure
  have hfin : ∃ R > 0, (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.thickening R (frontier Ω)) ≠ ⊤ :=
    ⟨1, one_pos, (hb.thickening).measure_lt_top.ne⟩
  have ht := tendsto_measure_thickening_of_isClosed hfin isClosed_frontier
  constructor
  · intro h0
    rw [h0] at ht
    exact ht
  · intro h
    exact tendsto_nhds_unique ht h
