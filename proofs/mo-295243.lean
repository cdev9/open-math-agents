import OMAStatements.S_mo_295243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295243.main := by
  intro n k A hn _ hrow
  have h1 : A.mulVec (fun _ => (1 : ℤ)) = fun _ => (k : ℤ) := by
    funext i
    simp [Matrix.mulVec, dotProduct, hrow i]
  have h2 : (A.adjugate * A).mulVec (fun _ => (1 : ℤ)) = fun _ => A.det := by
    rw [Matrix.adjugate_mul]
    funext i
    simp [Matrix.smul_mulVec]
  rw [← Matrix.mulVec_mulVec, h1] at h2
  have h3 := congrFun h2 ⟨0, hn⟩
  have hdvd : (k : ℤ) ∣ A.det := by
    rw [← h3]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.dvd_sum
    intro j _
    exact Dvd.intro_left _ rfl
  refine ⟨hdvd, fun hne => ?_⟩
  exact Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
