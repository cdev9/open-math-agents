import OMAStatements.S_mo_211274
import Mathlib

open scoped ComplexOrder

namespace OMA.Aux211274

noncomputable def f (A : Matrix (Fin 1) (Fin 1) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if A 0 0 = 0 then Matrix.diagonal ![1, 0] else 0

theorem hpsd (A : Matrix (Fin 1) (Fin 1) ℂ) : (f A).PosSemidef := by
  unfold f
  split_ifs
  · apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> simp
  · exact Matrix.PosSemidef.zero

theorem e00 : f 0 0 0 = 1 := by simp [f]

theorem e11 : f 0 1 1 = 0 := by simp [f]

end OMA.Aux211274

theorem OMA.solution : type_of% @OMA.S_mo_211274.main := by
  refine ⟨1, 2, OMA.Aux211274.f, fun A _ => OMA.Aux211274.hpsd A,
    fun A _ => (OMA.Aux211274.hpsd A).isHermitian, ?_, ?_, ?_⟩
  · intro hall
    have hA : (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ).PosSemidef := Matrix.PosSemidef.one
    have h := (hall 2 1 hA).dotProduct_mulVec_nonneg
      (fun p : Fin 2 × Fin 2 => if p = (0, 0) then (1 : ℂ) else if p = (1, 0) then -1 else 0)
    norm_num [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      OMA.S_mo_211274.amplify, OMA.Aux211274.f, Matrix.one_apply, Complex.nonneg_iff] at h
  · rintro ⟨L, hL⟩
    have h := hL 0
    rw [map_zero] at h
    have h00 : (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = OMA.Aux211274.f 0 0 0 :=
      congrFun (congrFun h 0) 0
    rw [OMA.Aux211274.e00] at h00
    simp at h00
  · refine ⟨0, ?_⟩
    intro c h
    have h00 : OMA.Aux211274.f 0 0 0 = c := by
      rw [h]
      simp
    have h11 : OMA.Aux211274.f 0 1 1 = c := by
      rw [h]
      simp
    rw [OMA.Aux211274.e00] at h00
    rw [OMA.Aux211274.e11] at h11
    exact one_ne_zero (h00.trans h11.symm)
