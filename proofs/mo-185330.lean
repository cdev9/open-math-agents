import OMAStatements.S_mo_185330
import Mathlib

namespace OMA.Aux185330
open OMA.S_mo_185330

theorem sq0 {a : ℝ} (h : a ^ 2 ≤ 0) : a = 0 :=
  (pow_eq_zero_iff (two_ne_zero)).mp (le_antisymm h (sq_nonneg a))

theorem G21 (a b : ℝ) (h1 : a + b = 0) (h2 : a * b = 0) : a = 0 ∧ b = 0 := by
  have h : a ^ 2 + b ^ 2 = 0 := by linear_combination (a + b) * h1 - 2 * h2
  exact ⟨sq0 (by linarith [sq_nonneg b]), sq0 (by linarith [sq_nonneg a])⟩

theorem G31 (a b c : ℝ) (h1 : a + b + c = 0) (h2 : a * b + a * c + b * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h : a ^ 2 + b ^ 2 + c ^ 2 = 0 := by linear_combination (a + b + c) * h1 - 2 * h2
  exact ⟨sq0 (by linarith [sq_nonneg b, sq_nonneg c]), sq0 (by linarith [sq_nonneg a, sq_nonneg c]),
    sq0 (by linarith [sq_nonneg a, sq_nonneg b])⟩

theorem G41 (a b c d : ℝ) (h1 : a + b + c + d = 0)
    (h2 : a * b + a * c + a * d + b * c + b * d + c * d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 := by
    linear_combination (a + b + c + d) * h1 - 2 * h2
  exact ⟨sq0 (by linarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]),
    sq0 (by linarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]),
    sq0 (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]),
    sq0 (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])⟩

theorem G32 (a b c : ℝ) (h2 : a * b + a * c + b * c = 0) (h3 : a * b * c = 0) :
    (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp_all

theorem G43 (a b c d : ℝ) (h3 : a * b * c + a * b * d + a * c * d + b * c * d = 0)
    (h4 : a * b * c * d = 0) :
    (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0) ∨ (b = 0 ∧ c = 0) ∨ (b = 0 ∧ d = 0) ∨
      (c = 0 ∧ d = 0) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
    simp_all

theorem G42nz (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h2 : a * b + a * c + a * d + b * c + b * d + c * d = 0)
    (h3 : a * b * c + a * b * d + a * c * d + b * c * d = 0) : False := by
  have h : (b * c * d) ^ 2 + (a * c * d) ^ 2 + (a * b * d) ^ 2 + (a * b * c) ^ 2 = 0 := by
    linear_combination (a * b * c + a * b * d + a * c * d + b * c * d) * h3 -
      2 * (a * b * c * d) * h2
  have hpos : 0 < (b * c * d) ^ 2 + (a * c * d) ^ 2 + (a * b * d) ^ 2 + (a * b * c) ^ 2 := by
    positivity
  linarith

theorem G42 (a b c d : ℝ) (h2 : a * b + a * c + a * d + b * c + b * d + c * d = 0)
    (h3 : a * b * c + a * b * d + a * c * d + b * c * d = 0) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ d = 0) ∨ (a = 0 ∧ c = 0 ∧ d = 0) ∨
      (b = 0 ∧ c = 0 ∧ d = 0) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
    first
      | exact (G42nz a b c d ha hb hc hd h2 h3).elim
      | simp_all

theorem s21 (x : Fin 2 → ℝ) : sigma 2 1 x = x 0 + x 1 := by
  have e : (Finset.univ : Finset (Fin 2)).powersetCard 1 =
      ([[0].toFinset, [1].toFinset] : List (Finset (Fin 2))).toFinset := by
    decide +kernel
  unfold sigma
  rw [e, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat rw [List.prod_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

theorem s22 (x : Fin 2 → ℝ) : sigma 2 2 x = x 0 * x 1 := by
  have e : (Finset.univ : Finset (Fin 2)).powersetCard 2 =
      ([[0, 1].toFinset] : List (Finset (Fin 2))).toFinset := by
    decide +kernel
  unfold sigma
  rw [e, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat rw [List.prod_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

theorem s31 (x : Fin 3 → ℝ) : sigma 3 1 x = x 0 + x 1 + x 2 := by
  have e : (Finset.univ : Finset (Fin 3)).powersetCard 1 =
      ([[0].toFinset, [1].toFinset, [2].toFinset] : List (Finset (Fin 3))).toFinset := by
    decide +kernel
  unfold sigma
  rw [e, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat rw [List.prod_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

theorem s32 (x : Fin 3 → ℝ) : sigma 3 2 x = x 0 * x 1 + x 0 * x 2 + x 1 * x 2 := by
  have e : (Finset.univ : Finset (Fin 3)).powersetCard 2 =
      ([[0, 1].toFinset, [0, 2].toFinset, [1, 2].toFinset] : List (Finset (Fin 3))).toFinset := by
    decide +kernel
  unfold sigma
  rw [e, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat rw [List.prod_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

theorem s33 (x : Fin 3 → ℝ) : sigma 3 3 x = x 0 * x 1 * x 2 := by
  have e : (Finset.univ : Finset (Fin 3)).powersetCard 3 =
      ([[0, 1, 2].toFinset] : List (Finset (Fin 3))).toFinset := by
    decide +kernel
  unfold sigma
  rw [e, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat rw [List.prod_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

theorem s41 (x : Fin 4 → ℝ) : sigma 4 1 x = x 0 + x 1 + x 2 + x 3 := by
  have e : (Finset.univ : Finset (Fin 4)).powersetCard 1 =
      ([[0].toFinset, [1].toFinset, [2].toFinset, [3].toFinset] : List (Finset (Fin 4))).toFinset := by
    decide +kernel
  unfold sigma
  rw [e, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat rw [List.prod_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

theorem s42 (x : Fin 4 → ℝ) : sigma 4 2 x = x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 := by
  have e : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      ([[0, 1].toFinset, [0, 2].toFinset, [0, 3].toFinset, [1, 2].toFinset, [1, 3].toFinset, [2, 3].toFinset] : List (Finset (Fin 4))).toFinset := by
    decide +kernel
  unfold sigma
  rw [e, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat rw [List.prod_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

theorem s43 (x : Fin 4 → ℝ) : sigma 4 3 x = x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3 := by
  have e : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
      ([[0, 1, 2].toFinset, [0, 1, 3].toFinset, [0, 2, 3].toFinset, [1, 2, 3].toFinset] : List (Finset (Fin 4))).toFinset := by
    decide +kernel
  unfold sigma
  rw [e, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat rw [List.prod_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

theorem s44 (x : Fin 4 → ℝ) : sigma 4 4 x = x 0 * x 1 * x 2 * x 3 := by
  have e : (Finset.univ : Finset (Fin 4)).powersetCard 4 =
      ([[0, 1, 2, 3].toFinset] : List (Finset (Fin 4))).toFinset := by
    decide +kernel
  unfold sigma
  rw [e, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat rw [List.prod_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

theorem z2 (x : Fin 2 → ℝ) : zeros 2 x = (if x 0 = 0 then 1 else 0) + (if x 1 = 0 then 1 else 0) := by
  unfold zeros
  rw [Finset.card_filter, Fin.sum_univ_two]

theorem z3 (x : Fin 3 → ℝ) : zeros 3 x = (if x 0 = 0 then 1 else 0) + (if x 1 = 0 then 1 else 0) + (if x 2 = 0 then 1 else 0) := by
  unfold zeros
  rw [Finset.card_filter, Fin.sum_univ_three]

theorem z4 (x : Fin 4 → ℝ) : zeros 4 x = (if x 0 = 0 then 1 else 0) + (if x 1 = 0 then 1 else 0) + (if x 2 = 0 then 1 else 0) + (if x 3 = 0 then 1 else 0) := by
  unfold zeros
  rw [Finset.card_filter, Fin.sum_univ_four]

end OMA.Aux185330

open OMA.S_mo_185330 OMA.Aux185330 in
theorem OMA.solution : type_of% @OMA.S_mo_185330.main := by
  intro n hn k hk1 hk2 x
  have hcases : (n = 2 ∧ k = 1) ∨ (n = 3 ∧ k = 1) ∨ (n = 3 ∧ k = 2) ∨ (n = 4 ∧ k = 1) ∨
      (n = 4 ∧ k = 2) ∨ (n = 4 ∧ k = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show sigma 2 1 x = 0 ∧ sigma 2 2 x = 0 ↔ 2 ≤ zeros 2 x
    rw [s21, s22, z2]
    constructor
    · rintro ⟨h1, h2⟩
      have hP := G21 _ _ h1 h2
      by_cases ha : x 0 = 0 <;> by_cases hb : x 1 = 0 <;>
        simp [ha, hb] at hP ⊢
    · intro hz
      by_cases ha : x 0 = 0 <;> by_cases hb : x 1 = 0 <;>
        simp [ha, hb] at hz ⊢
  · show sigma 3 1 x = 0 ∧ sigma 3 2 x = 0 ↔ 3 ≤ zeros 3 x
    rw [s31, s32, z3]
    constructor
    · rintro ⟨h1, h2⟩
      have hP := G31 _ _ _ h1 h2
      by_cases ha : x 0 = 0 <;> by_cases hb : x 1 = 0 <;> by_cases hc : x 2 = 0 <;>
        simp [ha, hb, hc] at hP ⊢
    · intro hz
      by_cases ha : x 0 = 0 <;> by_cases hb : x 1 = 0 <;> by_cases hc : x 2 = 0 <;>
        simp [ha, hb, hc] at hz ⊢
  · show sigma 3 2 x = 0 ∧ sigma 3 3 x = 0 ↔ 2 ≤ zeros 3 x
    rw [s32, s33, z3]
    constructor
    · rintro ⟨h1, h2⟩
      have hP := G32 _ _ _ h1 h2
      by_cases ha : x 0 = 0 <;> by_cases hb : x 1 = 0 <;> by_cases hc : x 2 = 0 <;>
        simp [ha, hb, hc] at hP ⊢
    · intro hz
      by_cases ha : x 0 = 0 <;> by_cases hb : x 1 = 0 <;> by_cases hc : x 2 = 0 <;>
        simp [ha, hb, hc] at hz ⊢
  · show sigma 4 1 x = 0 ∧ sigma 4 2 x = 0 ↔ 4 ≤ zeros 4 x
    rw [s41, s42, z4]
    constructor
    · rintro ⟨h1, h2⟩
      have hP := G41 _ _ _ _ h1 h2
      by_cases ha : x 0 = 0 <;> by_cases hb : x 1 = 0 <;> by_cases hc : x 2 = 0 <;> by_cases hd : x 3 = 0 <;>
        simp [ha, hb, hc, hd] at hP ⊢
    · intro hz
      by_cases ha : x 0 = 0 <;> by_cases hb : x 1 = 0 <;> by_cases hc : x 2 = 0 <;> by_cases hd : x 3 = 0 <;>
        simp [ha, hb, hc, hd] at hz ⊢
  · show sigma 4 2 x = 0 ∧ sigma 4 3 x = 0 ↔ 3 ≤ zeros 4 x
    rw [s42, s43, z4]
    constructor
    · rintro ⟨h1, h2⟩
      have hP := G42 _ _ _ _ h1 h2
      by_cases ha : x 0 = 0 <;> by_cases hb : x 1 = 0 <;> by_cases hc : x 2 = 0 <;> by_cases hd : x 3 = 0 <;>
        simp [ha, hb, hc, hd] at hP ⊢
    · intro hz
      by_cases ha : x 0 = 0 <;> by_cases hb : x 1 = 0 <;> by_cases hc : x 2 = 0 <;> by_cases hd : x 3 = 0 <;>
        simp [ha, hb, hc, hd] at hz ⊢
  · show sigma 4 3 x = 0 ∧ sigma 4 4 x = 0 ↔ 2 ≤ zeros 4 x
    rw [s43, s44, z4]
    constructor
    · rintro ⟨h1, h2⟩
      have hP := G43 _ _ _ _ h1 h2
      by_cases ha : x 0 = 0 <;> by_cases hb : x 1 = 0 <;> by_cases hc : x 2 = 0 <;> by_cases hd : x 3 = 0 <;>
        simp [ha, hb, hc, hd] at hP ⊢
    · intro hz
      by_cases ha : x 0 = 0 <;> by_cases hb : x 1 = 0 <;> by_cases hc : x 2 = 0 <;> by_cases hd : x 3 = 0 <;>
        simp [ha, hb, hc, hd] at hz ⊢
