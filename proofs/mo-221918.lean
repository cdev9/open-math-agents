import OMAStatements.S_mo_221918
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_221918.main := by
  intro k C hk hV
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * k := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (Fin n) (Fin n) ℝ, ∀ i j, J i j = 1 :=
    ⟨fun _ _ => 1, fun _ _ => rfl⟩
  have hV' := hV n J
  have htr : J.trace = n := by
    simp [Matrix.trace, hJ]
  have hJJt : J * J.transpose = (n : ℝ) • J := by
    ext i j
    simp [Matrix.mul_apply, hJ]
  have hJJ : J * J = (n : ℝ) • J := by
    ext i j
    simp [Matrix.mul_apply, hJ]
  have hpow : ∀ m : ℕ, ((n : ℝ) • J) ^ (m + 1) = ((n : ℝ) ^ (2 * m + 1)) • J := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, smul_mul_smul_comm, hJJ, smul_smul]
      congr 1 <;> ring
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have htr2 : ((J * J.transpose) ^ k).trace = (n : ℝ) ^ (2 * k) := by
    rw [hJJt, hm, hpow, Matrix.trace_smul, htr, smul_eq_mul]
    ring
  have htr1 : (J * J.transpose).trace = (n : ℝ) * n := by
    rw [hJJt, Matrix.trace_smul, htr, smul_eq_mul]
  have hquad : ∀ s : Fin n → Bool, OMA.S_mo_221918.quad J s =
      (∑ i, OMA.S_mo_221918.sign (s i)) ^ 2 := by
    intro s
    unfold OMA.S_mo_221918.quad
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hJ, mul_one]
  have hqt : OMA.S_mo_221918.quad J (fun _ => true) = (n : ℝ) ^ 2 := by
    rw [hquad]
    simp [OMA.S_mo_221918.sign]
  have hqf : OMA.S_mo_221918.quad J (fun _ => false) = (n : ℝ) ^ 2 := by
    rw [hquad]
    simp [OMA.S_mo_221918.sign]
  have hne : (fun _ : Fin n => true) ≠ (fun _ : Fin n => false) := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp at h0
  have h2 : |(n : ℝ) ^ 2 - J.trace| ^ (2 * k) = ((n : ℝ) ^ 2 - n) ^ (2 * k) := by
    rw [htr, pow_mul, sq_abs, ← pow_mul]
  have hlow : (2 : ℝ) * ((n : ℝ) ^ 2 - n) ^ (2 * k) ≤
      ∑ s : Fin n → Bool, |OMA.S_mo_221918.quad J s - J.trace| ^ (2 * k) := by
    have h1 : ∑ s ∈ ({fun _ => true, fun _ => false} : Finset (Fin n → Bool)),
        |OMA.S_mo_221918.quad J s - J.trace| ^ (2 * k) ≤
        ∑ s : Fin n → Bool, |OMA.S_mo_221918.quad J s - J.trace| ^ (2 * k) :=
      Finset.sum_le_univ_sum_of_nonneg (fun s => by positivity)
    rw [Finset.sum_pair hne, hqt, hqf, h2] at h1
    linarith
  rw [htr1, htr2] at hV'
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have h3 : (2 : ℝ) * ((n : ℝ) ^ 2 - n) ^ (2 * k) ≤
      2 ^ n * C * (((n : ℝ) * n) ^ k + (n : ℝ) ^ (2 * k)) := le_trans hlow hV'
  have h4 : ((n : ℝ) ^ 2 - n) ^ (2 * k) = (n : ℝ) ^ (2 * k) * ((n : ℝ) - 1) ^ (2 * k) := by
    rw [← mul_pow]
    congr 1
    ring
  have h5 : ((n : ℝ) * n) ^ k = (n : ℝ) ^ (2 * k) := by
    rw [← pow_two, ← pow_mul]
  rw [h4, h5] at h3
  have hpos : (0 : ℝ) < 2 * (n : ℝ) ^ (2 * k) := mul_pos two_pos (pow_pos hN _)
  have h6 : 2 * (n : ℝ) ^ (2 * k) * ((n : ℝ) - 1) ^ (2 * k) ≤
      2 * (n : ℝ) ^ (2 * k) * (2 ^ n * C) := by
    have e1 : 2 * (n : ℝ) ^ (2 * k) * ((n : ℝ) - 1) ^ (2 * k) =
        2 * ((n : ℝ) ^ (2 * k) * ((n : ℝ) - 1) ^ (2 * k)) := by ring
    have e2 : 2 * (n : ℝ) ^ (2 * k) * (2 ^ n * C) =
        2 ^ n * C * ((n : ℝ) ^ (2 * k) + (n : ℝ) ^ (2 * k)) := by ring
    rw [e1, e2]
    exact h3
  have h7 := le_of_mul_le_mul_left h6 hpos
  rw [hn] at h7
  exact h7
