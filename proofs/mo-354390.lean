import OMAStatements.S_mo_354390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α hα hroot n
  have hrel : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
    have : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n
        = α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by ring
    rw [this, hroot, mul_zero]
  have a3 := Int.floor_le (α ^ (n + 3))
  have b3 := Int.lt_floor_add_one (α ^ (n + 3))
  have a2 := Int.floor_le (α ^ (n + 2))
  have b2 := Int.lt_floor_add_one (α ^ (n + 2))
  have a1 := Int.floor_le (α ^ (n + 1))
  have b1 := Int.lt_floor_add_one (α ^ (n + 1))
  have a0 := Int.floor_le (α ^ n)
  have b0 := Int.lt_floor_add_one (α ^ n)
  have hlo : ((-2 : ℤ) : ℝ) < ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ : ℤ) : ℝ) := by
    push_cast
    linarith
  have hhi : ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ : ℤ) : ℝ) < ((3 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hlo' := Int.cast_lt.mp hlo
  have hhi' := Int.cast_lt.mp hhi
  apply Finset.prod_eq_zero (i := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋)
  · rw [Finset.mem_Icc]
    constructor <;> omega
  · exact sub_self _
