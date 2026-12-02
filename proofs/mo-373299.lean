import OMAStatements.S_mo_373299
import Mathlib

namespace OMA.Aux373299
open OMA.S_mo_373299

theorem mem_step (m : Fin 6 → Fin 6) (S : Finset (Fin 6)) (v : Fin 6) :
    v ∈ step m S ↔ v ∈ S ∨ m v ∈ S := by
  simp [step]

end OMA.Aux373299

open OMA.S_mo_373299 OMA.Aux373299 in
theorem OMA.solution : type_of% @OMA.S_mo_373299.main := by
  constructor
  · intro m1 m2 m3 h1 h2 h3 h12 h13 h23
    rw [Finset.eq_univ_iff_forall]
    intro v
    by_contra hv
    simp only [mem_step, Finset.mem_singleton, not_or] at hv
    obtain ⟨⟨⟨hv0, hv1⟩, hv2, hv3⟩, ⟨he0, he1⟩, he2, he3⟩ := hv
    have f1 : (0 : Fin 6) ≠ m1 0 := (h1 0).2.symm
    have f2 : (0 : Fin 6) ≠ m2 0 := (h2 0).2.symm
    have f3 : (0 : Fin 6) ≠ m2 (m1 0) := by
      intro h
      have h' := congrArg m2 h
      rw [(h2 _).1] at h'
      exact h12 0 h'.symm
    have f4 : (0 : Fin 6) ≠ v := Ne.symm hv0
    have f5 : (0 : Fin 6) ≠ m2 v := Ne.symm hv2
    have f6 : (0 : Fin 6) ≠ m3 v := Ne.symm he0
    have f7 : m1 0 ≠ m2 0 := h12 0
    have f8 : m1 0 ≠ m2 (m1 0) := (h2 _).2.symm
    have f9 : m1 0 ≠ v := by
      intro h; apply hv1; rw [← h]; exact (h1 0).1
    have f10 : m1 0 ≠ m2 v := by
      intro h; apply hv3; rw [← h]; exact (h1 0).1
    have f11 : m1 0 ≠ m3 v := by
      intro h; apply he1; rw [← h]; exact (h1 0).1
    have f12 : m2 0 ≠ m2 (m1 0) := by
      intro h
      have h' := congrArg m2 h
      rw [(h2 _).1, (h2 _).1] at h'
      exact f1 h'
    have f13 : m2 0 ≠ v := by
      intro h; apply hv2; rw [← h]; exact (h2 0).1
    have f14 : m2 0 ≠ m2 v := by
      intro h
      have h' := congrArg m2 h
      rw [(h2 _).1, (h2 _).1] at h'
      exact f4 h'
    have f15 : m2 0 ≠ m3 v := by
      intro h; apply he2; rw [← h]; exact (h2 0).1
    have f16 : m2 (m1 0) ≠ v := by
      intro h; apply hv3; rw [← h, (h2 _).1]; exact (h1 0).1
    have f17 : m2 (m1 0) ≠ m2 v := by
      intro h
      have h' := congrArg m2 h
      rw [(h2 _).1, (h2 _).1] at h'
      exact f9 h'
    have f18 : m2 (m1 0) ≠ m3 v := by
      intro h; apply he3; rw [← h, (h2 _).1]; exact (h1 0).1
    have f19 : v ≠ m2 v := (h2 v).2.symm
    have f20 : v ≠ m3 v := (h3 v).2.symm
    have f21 : m2 v ≠ m3 v := h23 v
    have hnd : [0, m1 0, m2 0, m2 (m1 0), v, m2 v, m3 v].Nodup := by
      simp [List.nodup_cons, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
        f16, f17, f18, f19, f20, f21]
    have hlen := hnd.length_le_card
    simp at hlen
  · refine ⟨![1, 0, 3, 2, 5, 4], ![2, 4, 0, 5, 1, 3], ![3, 5, 4, 0, 2, 1], ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    all_goals first
      | decide
      | (unfold OMA.S_mo_373299.IsPM; decide)
