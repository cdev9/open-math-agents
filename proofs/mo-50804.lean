import OMAStatements.S_mo_50804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_50804.main := by
  intro p hp α β
  have hq12 : (1 + 2 * p) ^ 12 ≠ 0 := pow_ne_zero 12 hp
  have hα : α * (1 + 2 * p) ^ 3 = p * (2 + p) ^ 3 := div_mul_cancel₀ _ (pow_ne_zero 3 hp)
  have hβ : β * (1 + 2 * p) = p ^ 3 * (2 + p) := div_mul_cancel₀ _ hp
  clear_value α β
  have t : ((α ^ 2 + β ^ 2 + 6 * α * β) ^ 2 - 16 * α * β * (4 * (1 + α * β) - 3 * (α + β)) ^ 2)
      * (1 + 2 * p) ^ 12
      = (((α * (1 + 2 * p) ^ 3) ^ 2 + (β * (1 + 2 * p)) ^ 2 * (1 + 2 * p) ^ 4
          + 6 * (α * (1 + 2 * p) ^ 3) * (β * (1 + 2 * p)) * (1 + 2 * p) ^ 2) ^ 2
        - 16 * (α * (1 + 2 * p) ^ 3) * (β * (1 + 2 * p))
          * (4 * ((1 + 2 * p) ^ 4 + (α * (1 + 2 * p) ^ 3) * (β * (1 + 2 * p)))
            - 3 * ((α * (1 + 2 * p) ^ 3) * (1 + 2 * p) + (β * (1 + 2 * p)) * (1 + 2 * p) ^ 3)) ^ 2) := by
    ring
  rw [hα, hβ] at t
  have key : (((p * (2 + p) ^ 3) ^ 2 + (p ^ 3 * (2 + p)) ^ 2 * (1 + 2 * p) ^ 4
          + 6 * (p * (2 + p) ^ 3) * (p ^ 3 * (2 + p)) * (1 + 2 * p) ^ 2) ^ 2
        - 16 * (p * (2 + p) ^ 3) * (p ^ 3 * (2 + p))
          * (4 * ((1 + 2 * p) ^ 4 + (p * (2 + p) ^ 3) * (p ^ 3 * (2 + p)))
            - 3 * ((p * (2 + p) ^ 3) * (1 + 2 * p) + (p ^ 3 * (2 + p)) * (1 + 2 * p) ^ 3)) ^ 2) = 0 := by
    ring
  rw [key] at t
  exact (mul_eq_zero.mp t).resolve_right hq12
