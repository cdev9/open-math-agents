import OMAStatements.S_mo_81123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81123.main := by
  intro G _ _
  haveI : NeZero ((Nat.card G : ℕ) : ℂ) :=
    ⟨by exact_mod_cast (Nat.card_pos (α := G)).ne'⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed
    (F := ℂ) (R := MonoidAlgebra ℂ G)
  refine ⟨n, d, e, fun i => Nat.pos_of_ne_zero (NeZero.ne (d i)), ?_⟩
  intro a
  have hA : IsUnit (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a) ↔ IsUnit a := by
    constructor
    · intro h
      have hbij := (Module.End.isUnit_iff _).mp h
      obtain ⟨b, hb⟩ := hbij.2 1
      have hab : a * b = 1 := hb
      have hba : b * a = 1 := by
        apply hbij.1
        show a * (b * a) = a * 1
        rw [← mul_assoc, hab, one_mul, mul_one]
      exact ⟨⟨a, b, hab, hba⟩, rfl⟩
    · intro h
      exact h.map (Algebra.lmul ℂ (MonoidAlgebra ℂ G))
  rw [← not_iff_not]
  push_neg
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, hA, ← isUnit_map_iff e,
    Pi.isUnit_iff]
  refine forall_congr' (fun i => ?_)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
