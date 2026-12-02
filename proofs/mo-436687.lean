import OMAStatements.S_mo_436687
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436687.main) := by
  intro h
  have h1 := h ℚ 1 0 (by norm_num) (fun _ _ => 1) (fun i j => j.elim0)
  obtain ⟨r, hr, a, b, hab, _⟩ := h1
  have hr0 : r = 0 := by omega
  subst hr0
  have h2 := congrFun (congrFun hab 0) 0
  simp [Matrix.mul_apply] at h2
