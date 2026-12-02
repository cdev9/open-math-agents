import OMAStatements.S_mo_343811
import Mathlib

open scoped commutatorElement

namespace OMA.Aux343811

theorem conj_comm {G : Type} [Group G] (h : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) (g x : G) :
    x * g * x⁻¹ * g = g * (x * g * x⁻¹) := by
  have e := commutatorElement_eq_one_iff_mul_comm.mp (h x g)
  rw [commutatorElement_def] at e
  have e1 : x * g * x⁻¹ * g = (x * g * x⁻¹ * g⁻¹ * g) * g := by group
  rw [e1, e]
  group

theorem conj_conj_comm {G : Type} [Group G] (h : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) (g a b : G) :
    (a * g * a⁻¹) * (b * g * b⁻¹) = (b * g * b⁻¹) * (a * g * a⁻¹) := by
  have h1 := conj_comm h (a * g * a⁻¹) (b * a⁻¹)
  have e2 : b * a⁻¹ * (a * g * a⁻¹) * (b * a⁻¹)⁻¹ = b * g * b⁻¹ := by group
  rw [e2] at h1
  exact h1.symm

theorem engel_d4 : ∀ x y : DihedralGroup 4, ⁅⁅x, y⁆, y⁆ = 1 := by decide +kernel

theorem nonab_d4 : (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 ≠
    DihedralGroup.sr 0 * DihedralGroup.r 1 := by decide +kernel

end OMA.Aux343811

theorem OMA.solution : type_of% @OMA.S_mo_343811.main := by
  refine ⟨?_, ⟨DihedralGroup 4, inferInstance, OMA.Aux343811.engel_d4, _, _,
    OMA.Aux343811.nonab_d4⟩⟩
  intro G _
  constructor
  · intro h x y
    have hy : y ∈ Subgroup.normalClosure ({y} : Set G) :=
      Subgroup.subset_normalClosure (Set.mem_singleton y)
    have hc : x * y * x⁻¹ ∈ Subgroup.normalClosure ({y} : Set G) :=
      Subgroup.normalClosure_normal.conj_mem y hy x
    have hxy : ⁅x, y⁆ ∈ Subgroup.normalClosure ({y} : Set G) := by
      rw [commutatorElement_def]
      exact Subgroup.mul_mem _ hc (Subgroup.inv_mem _ hy)
    exact commutatorElement_eq_one_iff_mul_comm.mpr (h y _ hxy y hy)
  · intro h g
    have hSS : ∀ a ∈ Group.conjugatesOfSet ({g} : Set G),
        ∀ b ∈ Group.conjugatesOfSet ({g} : Set G), a * b = b * a := by
      intro a ha b hb
      rw [Group.mem_conjugatesOfSet_iff] at ha hb
      obtain ⟨g1, hg1, ha⟩ := ha
      obtain ⟨g2, hg2, hb⟩ := hb
      rw [Set.mem_singleton_iff] at hg1 hg2
      subst hg1
      subst hg2
      obtain ⟨c, rfl⟩ := isConj_iff.mp ha
      obtain ⟨d, rfl⟩ := isConj_iff.mp hb
      exact OMA.Aux343811.conj_conj_comm h _ c d
    have hle1 : Subgroup.closure (Group.conjugatesOfSet ({g} : Set G)) ≤
        Subgroup.centralizer (Group.conjugatesOfSet ({g} : Set G)) := by
      rw [Subgroup.closure_le]
      intro a ha
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro b hb
      exact hSS b hb a ha
    have hle2 : Subgroup.closure (Group.conjugatesOfSet ({g} : Set G)) ≤
        Subgroup.centralizer
          (Subgroup.closure (Group.conjugatesOfSet ({g} : Set G)) : Set G) := by
      rw [Subgroup.closure_le]
      intro a ha
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro b hb
      exact (Subgroup.mem_centralizer_iff.mp (hle1 hb) a ha).symm
    intro a ha b hb
    have ha' : a ∈ Subgroup.closure (Group.conjugatesOfSet ({g} : Set G)) := ha
    have hb' : b ∈ Subgroup.closure (Group.conjugatesOfSet ({g} : Set G)) := hb
    exact (Subgroup.mem_centralizer_iff.mp (hle2 ha') b hb').symm
