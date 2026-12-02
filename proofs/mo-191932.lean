import OMAStatements.S_mo_191932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191932.main := by
  have hS1 : ∀ a b c : ℤ, OMA.S_mo_191932.S 1 a b c = 0 := by
    intro a b c
    unfold OMA.S_mo_191932.S
    ring
  have hS3 : ∀ a b c : ℤ, OMA.S_mo_191932.S 3 a b c = 24 * (a * b * c) := by
    intro a b c
    unfold OMA.S_mo_191932.S
    ring
  have hS7 : ∀ a b c : ℤ,
      OMA.S_mo_191932.S 7 a b c = -56 * (a * b * c) * OMA.S_mo_191932.Q a b c := by
    intro a b c
    unfold OMA.S_mo_191932.S OMA.S_mo_191932.Q
    ring
  have part1 : ∀ a b c d e f : ℤ,
      OMA.S_mo_191932.S 1 a b c = OMA.S_mo_191932.S 1 d e f ∧
      (a * b * c = d * e * f → OMA.S_mo_191932.Q a b c = OMA.S_mo_191932.Q d e f →
        OMA.S_mo_191932.S 3 a b c = OMA.S_mo_191932.S 3 d e f ∧
        OMA.S_mo_191932.S 7 a b c = OMA.S_mo_191932.S 7 d e f) := by
    intro a b c d e f
    refine ⟨by rw [hS1, hS1], fun h1 h2 => ⟨by rw [hS3, hS3, h1], by rw [hS7, hS7, h1, h2]⟩⟩
  have row : ∀ u1 u2 u3 u4 u5 : ℤ,
      OMA.S_mo_191932.Q (u1 * u2) (u3 * u4) (2 * u5) = OMA.S_mo_191932.Q (2 * u1 * u4) (u2 * u3) u5 →
      (u1 * u2) * (u3 * u4) * (2 * u5) = (2 * u1 * u4) * (u2 * u3) * u5 ∧
      OMA.S_mo_191932.Q (u1 * u2) (u3 * u4) (2 * u5) = OMA.S_mo_191932.Q (2 * u1 * u4) (u2 * u3) u5 ∧
      OMA.S_mo_191932.S 1 (u1 * u2) (u3 * u4) (2 * u5) = OMA.S_mo_191932.S 1 (2 * u1 * u4) (u2 * u3) u5 ∧
      OMA.S_mo_191932.S 3 (u1 * u2) (u3 * u4) (2 * u5) = OMA.S_mo_191932.S 3 (2 * u1 * u4) (u2 * u3) u5 ∧
      OMA.S_mo_191932.S 7 (u1 * u2) (u3 * u4) (2 * u5) = OMA.S_mo_191932.S 7 (2 * u1 * u4) (u2 * u3) u5 := by
    intro u1 u2 u3 u4 u5 hQ
    have h1 : (u1 * u2) * (u3 * u4) * (2 * u5) = (2 * u1 * u4) * (u2 * u3) * u5 := by ring
    obtain ⟨p1, p2⟩ := part1 (u1 * u2) (u3 * u4) (2 * u5) (2 * u1 * u4) (u2 * u3) u5
    exact ⟨h1, hQ, p1, (p2 h1 hQ).1, (p2 h1 hQ).2⟩
  refine ⟨part1, ?_⟩
  intro u hu
  simp only [OMA.S_mo_191932.table, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row 127 139 313 1 23647 (by norm_num [OMA.S_mo_191932.Q])
  · exact row 227 27 113 13 1305 (by norm_num [OMA.S_mo_191932.Q])
  · exact row 14737 139 15899 25 544069 (by norm_num [OMA.S_mo_191932.Q])
  · exact row 303 304 338 37 24616 (by norm_num [OMA.S_mo_191932.Q])
  · exact row 431 187 365 49 6929 (by norm_num [OMA.S_mo_191932.Q])
  · exact row 871 163 4364 127 254405 (by norm_num [OMA.S_mo_191932.Q])
  · exact row 439 2459 247 1175 261851 (by norm_num [OMA.S_mo_191932.Q])
