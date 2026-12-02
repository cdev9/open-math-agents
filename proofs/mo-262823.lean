import OMAStatements.S_mo_262823
import Mathlib

namespace OMA.Aux262823

noncomputable def phi : Zsqrtd 2 →+* ℝ := Zsqrtd.toReal (by norm_num)

theorem phi_u : phi ⟨1, 1⟩ = 1 + Real.sqrt 2 := by
  simp [phi, Zsqrtd.toReal]

theorem phi_v : phi ⟨1, -1⟩ = 1 - Real.sqrt 2 := by
  simp [phi, Zsqrtd.toReal]
  try ring

end OMA.Aux262823

theorem OMA.solution : type_of% @OMA.S_mo_262823.main := by
  have hmul1 : (⟨1, 1⟩ : Zsqrtd 2) * ⟨-1, 1⟩ = 1 := by decide
  have hmul2 : (⟨1, -1⟩ : Zsqrtd 2) * ⟨-1, -1⟩ = 1 := by decide
  have hmul3 : (⟨1, 1⟩ : Zsqrtd 2) * ⟨1, -1⟩ = -1 := by decide
  refine ⟨⟨⟨⟨1, 1⟩, ⟨-1, 1⟩, hmul1, by rw [mul_comm]; exact hmul1⟩, rfl⟩,
    ⟨⟨⟨1, -1⟩, ⟨-1, -1⟩, hmul2, by rw [mul_comm]; exact hmul2⟩, rfl⟩, ?_⟩
  intro u v hu hv
  have hs : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · intro heq
    have hmem : v ∈ Subgroup.zpowers u := by
      rw [heq]
      exact Subgroup.mem_zpowers v
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have h1 : ((Units.map (OMA.Aux262823.phi : Zsqrtd 2 →* ℝ) (u ^ k) : ℝˣ) : ℝ)
        = (1 + Real.sqrt 2) ^ k := by
      rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map]
      congr 1
      show OMA.Aux262823.phi (u : Zsqrtd 2) = _
      rw [hu, OMA.Aux262823.phi_u]
    rw [hk, Units.coe_map] at h1
    have h2 : OMA.Aux262823.phi (v : Zsqrtd 2) = (1 + Real.sqrt 2) ^ k := h1
    rw [hv, OMA.Aux262823.phi_v] at h2
    have h3 : (0 : ℝ) < (1 + Real.sqrt 2) ^ k := zpow_pos (by positivity) k
    linarith
  · have huv : u * v = -1 := by
      apply Units.ext
      rw [Units.val_mul, hu, hv, Units.val_neg, Units.val_one]
      exact hmul3
    have hu2 : u = (-1) * v⁻¹ := by
      rw [← huv]
      simp
    have hv2 : v = (-1) * u⁻¹ := by
      rw [← huv, mul_comm u v]
      simp
    apply le_antisymm
    · rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨Subgroup.subset_closure (by simp), ?_⟩
      rw [SetLike.mem_coe, hu2]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
    · rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨Subgroup.subset_closure (by simp), ?_⟩
      rw [SetLike.mem_coe, hv2]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
