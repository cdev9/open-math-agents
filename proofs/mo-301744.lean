import OMAStatements.S_mo_301744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301744.main := by
  intro codes leTest hcont hrefl hanti
  have hdisc : DiscreteTopology codes := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hopen : IsOpen (leTest ⁻¹' {true}) := (isOpen_discrete _).preimage hcont
    have hx : (x, x) ∈ leTest ⁻¹' {true} := hrefl x
    obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := isOpen_prod_iff.mp hopen x x hx
    have hW : u ∩ v = {x} := by
      ext y
      constructor
      · rintro ⟨hyu, hyv⟩
        have h1 : leTest (x, y) = true := huv (Set.mk_mem_prod hxu hyv)
        have h2 : leTest (y, x) = true := huv (Set.mk_mem_prod hyu hxv)
        exact (hanti x y h1 h2).symm
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact ⟨hxu, hxv⟩
    rw [← hW]
    exact hu.inter hv
  exact countable_of_Lindelof_of_discrete
