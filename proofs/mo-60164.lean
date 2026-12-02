import OMAStatements.S_mo_60164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_60164.main := by
  intro f hf hmaps
  have h0 := hmaps (Set.left_mem_Icc.mpr (zero_le_one' ℝ))
  have h1 := hmaps (Set.right_mem_Icc.mpr (zero_le_one' ℝ))
  have hg : ContinuousOn (fun x => f x - x) (Set.Icc 0 1) := hf.sub continuousOn_id
  have hivt := intermediate_value_Icc' (zero_le_one' ℝ) hg
  have hmem : (0:ℝ) ∈ Set.Icc (f 1 - 1) (f 0 - 0) := by
    constructor
    · linarith [h1.2]
    · linarith [h0.1]
  obtain ⟨x, hx, hx0⟩ := hivt hmem
  have hx0' : f x - x = 0 := hx0
  exact ⟨x, hx, by linarith⟩
