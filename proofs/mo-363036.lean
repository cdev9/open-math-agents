import OMAStatements.S_mo_363036
import Mathlib

namespace OMA.Aux363036

def X : Set ℝ := {0, 1}

theorem flip_mem (x : X) : (1 : ℝ) - x.1 ∈ X := by
  rcases x.2 with h | h
  · rw [h]; right; show (1 : ℝ) - 0 = 1; norm_num
  · have h' : (x : ℝ) = 1 := h
    rw [h']; left; norm_num

def f (x : X) : X := ⟨1 - x.1, flip_mem x⟩

end OMA.Aux363036

open OMA.Aux363036 in
theorem OMA.solution : type_of% @OMA.S_mo_363036.main := by
  refine ⟨X, inferInstance, ⟨⟨0, Or.inl rfl⟩⟩, ?_, f, ?_, ?_⟩
  · exact isCompact_iff_isCompact_univ.mp (Set.toFinite ({0, 1} : Set ℝ)).isCompact
  · exact Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  · intro x hx
    have h2 : (1 : ℝ) - x.1 = x.1 := congrArg Subtype.val hx
    rcases x.2 with h | h
    · rw [h] at h2; norm_num at h2
    · have h' : (x : ℝ) = 1 := h
      rw [h'] at h2; norm_num at h2
