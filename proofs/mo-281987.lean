import OMAStatements.S_mo_281987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_281987.main := by
  constructor
  · intro H V _ _ y x u v hu hv
    constructor
    · rintro ⟨a, b, hab⟩ i i' j j'
      have h1 := hab i j
      have h2 := hab i' j
      have h3 := hab i j'
      have h4 := hab i' j'
      simp only [div_eq_mul_inv] at h1 h2 h3 h4
      linear_combination h1 - h2 - h3 + h4
    · intro hrect
      obtain ⟨i0⟩ := ‹Nonempty H›
      obtain ⟨j0⟩ := ‹Nonempty V›
      refine ⟨fun i => y i * (v j0)⁻¹ - x j0 * (u i)⁻¹,
        fun j => (y i0 * (v j0)⁻¹ - x j0 * (u i0)⁻¹) - (y i0 * (v j)⁻¹ - x j * (u i0)⁻¹), ?_⟩
      intro i j
      have h := hrect i i0 j j0
      simp only [div_eq_mul_inv]
      linear_combination h
  · refine ⟨![0, 1], ![0, 1], ![1, Real.sqrt 2], ![1, Real.sqrt 2], ![0, 1], ![0, 1],
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simp
    · intro i
      fin_cases i <;> simp
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · simpa using irrational_sqrt_two
