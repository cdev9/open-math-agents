import OMAStatements.S_mo_260270
import Mathlib

namespace OMA.Aux260270

variable {G : Type} [Group G]

def E (P : Subgroup G) : Subgroup G where
  carrier := {x | x ∈ P ∧ (∀ y ∈ P, y * x = x * y) ∧ x ^ 2 = 1}
  one_mem' := ⟨P.one_mem, fun y _ => by simp, by simp⟩
  mul_mem' := by
    rintro x x' ⟨hx, hxc, hx2⟩ ⟨hx', hxc', hx2'⟩
    refine ⟨P.mul_mem hx hx', fun y hy => ?_, ?_⟩
    · calc y * (x * x') = (y * x) * x' := by rw [mul_assoc]
        _ = (x * y) * x' := by rw [hxc y hy]
        _ = x * (y * x') := by rw [mul_assoc]
        _ = x * (x' * y) := by rw [hxc' y hy]
        _ = x * x' * y := by rw [mul_assoc]
    · have hc : x' * x = x * x' := hxc x' hx'
      calc (x * x') ^ 2 = x * (x' * x) * x' := by
            rw [pow_two]
            group
        _ = x * (x * x') * x' := by rw [hc]
        _ = x ^ 2 * x' ^ 2 := by
            rw [pow_two, pow_two]
            group
        _ = 1 := by rw [hx2, hx2', one_mul]
  inv_mem' := by
    rintro x ⟨hx, hxc, hx2⟩
    refine ⟨P.inv_mem hx, fun y hy => ?_, ?_⟩
    · have h := hxc y hy
      calc y * x⁻¹ = x⁻¹ * (x * y) * x⁻¹ := by group
        _ = x⁻¹ * (y * x) * x⁻¹ := by rw [h]
        _ = x⁻¹ * y := by group
    · rw [inv_pow, hx2, inv_one]

end OMA.Aux260270

theorem OMA.solution : type_of% @OMA.S_mo_260270.main := by
  intro G _ _ g
  constructor
  · rintro ⟨P, hPne, hP, hg⟩
    rw [Subgroup.mem_normalizer_iff] at hg
    refine ⟨OMA.Aux260270.E P, ?_, ?_, ?_⟩
    · haveI hnt : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).mpr hPne
      haveI hcn : Nontrivial (Subgroup.center P) := hP.center_nontrivial
      obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center P)
      have hz1 : (z : P) ≠ 1 := fun h => hz (Subtype.ext h)
      have hex : ∃ k : ℕ, (z : P) ^ 2 ^ k = 1 := hP (z : P)
      classical
      have hk0 : Nat.find hex ≠ 0 := by
        intro h0
        have h1 := Nat.find_spec hex
        rw [h0, pow_zero, pow_one] at h1
        exact hz1 h1
      obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
      have hwne : ¬ ((z : P) ^ 2 ^ j = 1) := Nat.find_min hex (by omega)
      have hw2 : ((z : P) ^ 2 ^ j) ^ 2 = 1 := by
        have h1 := Nat.find_spec hex
        rw [hj, pow_succ, pow_mul] at h1
        exact h1
      have hwc : ∀ y : P, y * (z : P) ^ 2 ^ j = (z : P) ^ 2 ^ j * y := by
        intro y
        have hzc : (z : P) ^ 2 ^ j ∈ Subgroup.center P := Subgroup.pow_mem _ z.2 _
        exact Subgroup.mem_center_iff.mp hzc y
      intro hbot
      have hmem : (((z : P) ^ 2 ^ j : P) : G) ∈ OMA.Aux260270.E P := by
        refine ⟨((z : P) ^ 2 ^ j).2, fun y hy => ?_, ?_⟩
        · have h1 := congrArg Subtype.val (hwc ⟨y, hy⟩)
          simpa using h1
        · have h1 := congrArg Subtype.val hw2
          simpa using h1
      rw [hbot, Subgroup.mem_bot] at hmem
      apply hwne
      exact Subtype.ext hmem
    · intro x hx
      exact hx.2.2
    · rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · rintro ⟨hxP, hxc, hx2⟩
        refine ⟨(hg x).mp hxP, fun y hy => ?_, ?_⟩
        · have hy' : g⁻¹ * y * g ∈ P := by
            rw [hg (g⁻¹ * y * g)]
            have e : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
            rw [e]
            exact hy
          have hc := hxc _ hy'
          calc y * (g * x * g⁻¹) = g * (g⁻¹ * y * g * x) * g⁻¹ := by group
            _ = g * (x * (g⁻¹ * y * g)) * g⁻¹ := by rw [hc]
            _ = g * x * g⁻¹ * y := by group
        · rw [conj_pow, hx2, mul_one, mul_inv_cancel]
      · rintro ⟨hxP, hxc, hx2⟩
        refine ⟨(hg x).mpr hxP, fun y hy => ?_, ?_⟩
        · have hy' : g * y * g⁻¹ ∈ P := (hg y).mp hy
          have hc := hxc _ hy'
          calc y * x = g⁻¹ * (g * y * g⁻¹ * (g * x * g⁻¹)) * g := by group
            _ = g⁻¹ * (g * x * g⁻¹ * (g * y * g⁻¹)) * g := by rw [hc]
            _ = x * y := by group
        · rw [conj_pow] at hx2
          calc x ^ 2 = g⁻¹ * (g * x ^ 2 * g⁻¹) * g := by group
            _ = 1 := by
                rw [hx2]
                group
  · rintro ⟨E, hEne, hE2, hg⟩
    refine ⟨E, hEne, ?_, hg⟩
    intro x
    refine ⟨1, ?_⟩
    apply Subtype.ext
    rw [pow_one]
    simpa using hE2 x.1 x.2
