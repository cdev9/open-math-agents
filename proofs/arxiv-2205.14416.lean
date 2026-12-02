import OMAStatements.S_arxiv_2205_14416
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_14416.main := by
  intro q z w hq hz hw hzw
  obtain ⟨Z, hZ⟩ : ∃ Z : ℂ, Z = (q : ℂ) + z := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℂ, W = (q : ℂ) + w := ⟨_, rfl⟩
  rw [← hZ, ← hW]
  have hZre : Z.re = q + z.re := by rw [hZ]; simp
  have hWre : W.re = q + w.re := by rw [hW]; simp
  have hZW : ‖Z - W‖ ≤ q := by
    have e : Z - W = z - w := by rw [hZ, hW]; ring
    rw [e]; exact hzw
  have hZn : q ≤ ‖Z‖ := by
    have h := Complex.re_le_norm Z
    linarith
  have hWn : ‖W‖ ≤ 2 * ‖Z‖ := by
    have h := norm_sub_norm_le W Z
    rw [norm_sub_rev] at h
    linarith
  have hZpos : 0 < ‖Z‖ := by linarith
  have hWrepos : 0 < W.re := by linarith
  have hWpos : 0 < ‖W‖ := lt_of_lt_of_le hWrepos (Complex.re_le_norm W)
  have hre : Z.re ≤ 2 * W.re := by
    have h1 : (Z - W).re ≤ ‖Z - W‖ := Complex.re_le_norm (Z - W)
    rw [Complex.sub_re] at h1
    linarith
  rw [one_div, one_div, Complex.inv_re, Complex.inv_re, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  have hW2 : ‖W‖ ^ 2 ≤ 4 * ‖Z‖ ^ 2 := by nlinarith
  have hZ2pos : 0 < ‖Z‖ ^ 2 := by positivity
  have hW2pos : 0 < ‖W‖ ^ 2 := by positivity
  have e : 8 * (W.re / ‖W‖ ^ 2) = 8 * W.re / ‖W‖ ^ 2 := by ring
  rw [e, div_le_div_iff₀ hZ2pos hW2pos]
  have s1 : Z.re * ‖W‖ ^ 2 ≤ 2 * W.re * ‖W‖ ^ 2 := mul_le_mul_of_nonneg_right hre hW2pos.le
  have s2 : 2 * W.re * ‖W‖ ^ 2 ≤ 2 * W.re * (4 * ‖Z‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hW2 (by linarith)
  linarith
