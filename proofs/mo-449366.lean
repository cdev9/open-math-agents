import OMAStatements.S_mo_449366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449366.main := by
  intro f n w x hf h0 h1
  have h := hf.map_sum_le (t := Finset.univ) (w := w) (p := x) (fun i _ => h0 i) h1
    (fun i _ => Set.mem_univ _)
  simpa [smul_eq_mul] using h
