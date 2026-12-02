import OMAStatements.S_mo_86597
import Mathlib

namespace OMA.Aux86597

theorem key (s : Set ℝ) (f : ℝ → ℝ) (hf : StrictConvexOn ℝ s f) (x y z : ℝ)
    (hx : x ∈ s) (hz : z ∈ s) (hfx : f x = 0) (hfy : f y = 0) (hfz : f z = 0)
    (hxy : x < y) (hyz : y < z) : False := by
  have hxz : x < z := hxy.trans hyz
  have hne : z - x ≠ 0 := (sub_pos.mpr hxz).ne'
  have ha : 0 < (z - y) / (z - x) := div_pos (by linarith) (by linarith)
  have hb : 0 < (y - x) / (z - x) := div_pos (by linarith) (by linarith)
  have hab : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by
    field_simp
    ring
  have h := hf.2 hx hz hxz.ne ha hb hab
  have hy : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hy, hfx, hfz, hfy] at h
  simp at h

end OMA.Aux86597

theorem OMA.solution : type_of% @OMA.S_mo_86597.main := by
  intro s f hf
  by_contra hcon
  rw [not_le] at hcon
  have h3 : (3 : ℕ∞) ≤ {x | x ∈ s ∧ f x = 0}.encard := by
    rw [show (3 : ℕ∞) = 2 + 1 from rfl]
    exact Order.add_one_le_of_lt hcon
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.mp ht
  have hx := hts (show x ∈ ({x, y, z} : Set ℝ) by simp)
  have hy := hts (show y ∈ ({x, y, z} : Set ℝ) by simp)
  have hz := hts (show z ∈ ({x, y, z} : Set ℝ) by simp)
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact OMA.Aux86597.key s f hf x y z hx.1 hz.1 hx.2 hy.2 hz.2 h1 h3
  · exact OMA.Aux86597.key s f hf x z y hx.1 hy.1 hx.2 hz.2 hy.2 h2 h3
  · exfalso; linarith
  · exact OMA.Aux86597.key s f hf z x y hz.1 hy.1 hz.2 hx.2 hy.2 h2 h1
  · exact OMA.Aux86597.key s f hf y x z hy.1 hz.1 hy.2 hx.2 hz.2 h1 h2
  · exfalso; linarith
  · exact OMA.Aux86597.key s f hf y z x hy.1 hx.1 hy.2 hz.2 hx.2 h3 h2
  · exact OMA.Aux86597.key s f hf z y x hz.1 hx.1 hz.2 hy.2 hx.2 h3 h1
