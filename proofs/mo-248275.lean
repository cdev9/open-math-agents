import OMAStatements.S_mo_248275
import Mathlib

namespace OMA.Aux248275

variable (K : Type) [Field K]

def T : Subalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    have ha' : a 1 0 = 0 := ha
    have hb' : b 1 0 = 0 := hb
    show (a * b) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha', hb']
    simp
  add_mem' := by
    intro a b ha hb
    have ha' : a 1 0 = 0 := ha
    have hb' : b 1 0 = 0 := hb
    show (a + b) 1 0 = 0
    rw [Matrix.add_apply, ha', hb', add_zero]
  algebraMap_mem' := by
    intro r
    show (algebraMap K (Matrix (Fin 2) (Fin 2) K) r) 1 0 = 0
    simp [Matrix.algebraMap_matrix_apply]

variable {K}

lemma low (x : T K) : x.1 1 0 = 0 := x.2

lemma mul00 (x y : T K) : (x * y).1 0 0 = x.1 0 0 * y.1 0 0 := by
  show (x.1 * y.1) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, low y, mul_zero, add_zero]

lemma mul01 (x y : T K) : (x * y).1 0 1 = x.1 0 0 * y.1 0 1 + x.1 0 1 * y.1 1 1 := by
  show (x.1 * y.1) 0 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

lemma mul11 (x y : T K) : (x * y).1 1 1 = x.1 1 1 * y.1 1 1 := by
  show (x.1 * y.1) 1 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, low x, zero_mul, zero_add]

lemma ext' (x y : T K) (h00 : x.1 0 0 = y.1 0 0) (h01 : x.1 0 1 = y.1 0 1)
    (h11 : x.1 1 1 = y.1 1 1) : x = y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · show x.1 1 0 = y.1 1 0
    rw [low x, low y]
  · exact h11

lemma zero_entry (i j : Fin 2) : (0 : T K).1 i j = 0 := rfl

def e11 : T K := ⟨!![1, 0; 0, 0], rfl⟩
def e22 : T K := ⟨!![0, 0; 0, 1], rfl⟩
def e12 : T K := ⟨!![0, 1; 0, 0], rfl⟩

def I : Submodule K (T K) where
  carrier := {x | x.1 0 0 = 0}
  add_mem' := by
    intro a b ha hb
    have ha' : a.1 0 0 = 0 := ha
    have hb' : b.1 0 0 = 0 := hb
    show (a.1 + b.1) 0 0 = 0
    rw [Matrix.add_apply, ha', hb', add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro c x hx
    have hx' : x.1 0 0 = 0 := hx
    show (c • x.1) 0 0 = 0
    rw [Matrix.smul_apply, hx', smul_zero]

def J : Submodule K (T K) where
  carrier := {x | x.1 1 1 = 0}
  add_mem' := by
    intro a b ha hb
    have ha' : a.1 1 1 = 0 := ha
    have hb' : b.1 1 1 = 0 := hb
    show (a.1 + b.1) 1 1 = 0
    rw [Matrix.add_apply, ha', hb', add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro c x hx
    have hx' : x.1 1 1 = 0 := hx
    show (c • x.1) 1 1 = 0
    rw [Matrix.smul_apply, hx', smul_zero]

lemma memI (x : T K) : x ∈ (I : Submodule K (T K)) ↔ x.1 0 0 = 0 := Iff.rfl
lemma memJ (x : T K) : x ∈ (J : Submodule K (T K)) ↔ x.1 1 1 = 0 := Iff.rfl

lemma e11_mul (x : T K) (hx : x.1 1 1 = 0) : x = e11 * x := by
  apply ext'
  · rw [mul00]
    show x.1 0 0 = 1 * x.1 0 0
    rw [one_mul]
  · rw [mul01]
    show x.1 0 1 = 1 * x.1 0 1 + 0 * x.1 1 1
    rw [one_mul, zero_mul, add_zero]
  · rw [mul11, hx]
    show (0 : K) = 0 * 0
    rw [zero_mul]

lemma mul_e22 (x : T K) (hx : x.1 0 0 = 0) : x = x * e22 := by
  apply ext'
  · rw [mul00, hx, zero_mul]
  · rw [mul01, hx]
    show x.1 0 1 = 0 * 0 + x.1 0 1 * 1
    rw [zero_mul, zero_add, mul_one]
  · rw [mul11]
    show x.1 1 1 = x.1 1 1 * 1
    rw [mul_one]

lemma prod_zero (m n : T K) (hm : m.1 0 0 = 0) (hn : n.1 1 1 = 0) : m * n = 0 := by
  apply ext'
  · rw [mul00, hm, zero_mul, zero_entry]
  · rw [mul01, hm, hn, zero_mul, mul_zero, add_zero, zero_entry]
  · rw [mul11, hn, mul_zero, zero_entry]

end OMA.Aux248275

open OMA.Aux248275 in
theorem OMA.solution : type_of% @OMA.S_mo_248275.main := by
  intro K _
  refine ⟨T K, inferInstance, inferInstance, I, J, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a x hx
    rw [memI] at hx
    constructor
    · rw [memI, mul00, hx, mul_zero]
    · rw [memI, mul00, hx, zero_mul]
  · intro a x hx
    rw [memJ] at hx
    constructor
    · rw [memJ, mul11, hx, mul_zero]
    · rw [memJ, mul11, hx, zero_mul]
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro m hm n hn
      rw [memI] at hm
      rw [memI, mul00, hm, zero_mul]
    · intro x hx
      rw [mul_e22 x hx]
      exact Submodule.mul_mem_mul hx rfl
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro m hm n hn
      rw [memJ] at hn
      rw [memJ, mul11, hn, mul_zero]
    · intro x hx
      rw [e11_mul x hx]
      exact Submodule.mul_mem_mul rfl hx
  · rw [eq_bot_iff, Submodule.mul_le]
    intro m hm n hn
    rw [Submodule.mem_bot]
    exact prod_zero m n hm hn
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro m hm n hn
      rw [memJ] at hm
      rw [memI] at hn
      constructor
      · rw [SetLike.mem_coe, memI, mul00, hn, mul_zero]
      · rw [SetLike.mem_coe, memJ, mul11, hm, zero_mul]
    · rintro x ⟨hxI, hxJ⟩
      rw [e11_mul x hxJ]
      exact Submodule.mul_mem_mul rfl hxI
  · intro hbot
    have hmem : (e12 : T K) ∈ (I : Submodule K (T K)) ⊓ J := ⟨rfl, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun x : T K => x.1 0 1) hmem
    exact one_ne_zero h1
  · rw [eq_bot_iff, Submodule.mul_le]
    rintro m ⟨hmI, hmJ⟩ n ⟨hnI, hnJ⟩
    rw [Submodule.mem_bot]
    exact prod_zero m n hmI hnJ
