import OMAStatements.S_mo_282245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282245.main := by
  intro g Λ b r _ E R _ _ _ _ d pos _ leftBlock rightBlock
  constructor
  · intro hbij i
    obtain ⟨x, hx⟩ := hbij.2 (b.coord (Sum.inr i))
    have h := rightBlock x i
    rw [hx] at h
    have h1 : b.coord (Sum.inr i) (b (Sum.inr i)) = 1 := by simp
    rw [h1] at h
    exact Int.eq_one_of_dvd_one (pos i).le ⟨_, h⟩
  · intro hd
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hz : b.equivFun x = 0 := by
        funext j
        rcases j with i | i
        · have h := rightBlock x i
          rw [hx, hd i] at h
          simpa using h.symm
        · have h := leftBlock x i
          rw [hx, hd i] at h
          simpa using h.symm
      exact b.equivFun.map_eq_zero_iff.mp hz
    · intro φ
      refine ⟨b.equivFun.symm (Sum.elim (fun i => φ (b (Sum.inr i)))
        (fun i => -φ (b (Sum.inl i)))), ?_⟩
      apply b.ext
      intro j
      rcases j with i | i
      · rw [leftBlock, hd i, LinearEquiv.apply_symm_apply]; simp
      · rw [rightBlock, hd i, LinearEquiv.apply_symm_apply]; simp
