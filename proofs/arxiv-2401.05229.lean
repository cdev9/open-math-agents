import OMAStatements.S_arxiv_2401_05229
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_05229.main := by
  intro π _ O _ hnil
  have hne : ∃ j : ℕ, 1 ≤ j ∧
      (⊤ : Subgroup (OMA.S_arxiv_2401_05229.OAb π O)).lowerCentralSeries j = ⊥ := by
    obtain ⟨j, hj⟩ := hnil
    refine ⟨j + 1, by omega, ?_⟩
    rw [eq_bot_iff, ← hj]
    exact Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ j)
  have hmem := Nat.sInf_mem hne
  have hc1 : 1 ≤ OMA.S_arxiv_2401_05229.nilClass (OMA.S_arxiv_2401_05229.OAb π O) := hmem.1
  have hc2 : (⊤ : Subgroup (OMA.S_arxiv_2401_05229.OAb π O)).lowerCentralSeries
      (OMA.S_arxiv_2401_05229.nilClass (OMA.S_arxiv_2401_05229.OAb π O)) = ⊥ := hmem.2
  constructor
  · unfold OMA.S_arxiv_2401_05229.orbitDepth
    apply Nat.sInf_le
    refine ⟨by omega, ?_⟩
    have htop : (⊤ : Subgroup π).map
        (QuotientGroup.mk' (O ⊓ (⊤ : Subgroup π).lowerCentralSeries 1)) = ⊤ := by
      rw [← MonoidHom.range_eq_map]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)
    have hmap : ((⊤ : Subgroup π).lowerCentralSeries
        (OMA.S_arxiv_2401_05229.nilClass (OMA.S_arxiv_2401_05229.OAb π O))).map
        (QuotientGroup.mk' (O ⊓ (⊤ : Subgroup π).lowerCentralSeries 1)) = ⊥ := by
      rw [Subgroup.map_lowerCentralSeries, htop]
      exact hc2
    have hle := (Subgroup.map_eq_bot_iff _).mp hmap
    rw [QuotientGroup.ker_mk'] at hle
    rw [Subgroup.lowerCentralSeries_succ]
    exact inf_le_right.trans (Subgroup.commutator_mono (hle.trans inf_le_left) le_rfl)
  · unfold OMA.S_arxiv_2401_05229.derivedLength
    apply Nat.sInf_le
    refine ⟨hc1, ?_⟩
    rw [eq_bot_iff, ← hc2]
    apply Subgroup.derived_le_lower_central
