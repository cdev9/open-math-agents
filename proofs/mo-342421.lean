import OMAStatements.S_mo_342421
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342421.main := by
  intro X _ Ω A hΩ hK hA hfr f
  set K : Set Ω := {z : Ω | (z : X) ∉ A} with hKdef
  have hKc : IsCompact K := by
    rw [Subtype.isCompact_iff]
    have himg : (Subtype.val '' K : Set X) = closure Ω ∩ Aᶜ := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨subset_closure z.2, hz⟩
      · rintro ⟨hp1, hp2⟩
        have hpΩ : p ∈ Ω := by
          by_contra hn
          apply hp2
          apply hfr
          rw [frontier, hΩ.interior_eq]
          exact ⟨hp1, hn⟩
        exact ⟨⟨p, hpΩ⟩, hp2, rfl⟩
    rw [himg]
    exact hK.inter_right hA.isClosed_compl
  have hcont : Continuous (fun z : Ω => ‖(f z : ℂ)‖) :=
    continuous_norm.comp (continuous_subtype_val.comp f.continuous)
  have hlt : ∀ z : Ω, ‖(f z : ℂ)‖ < 1 := fun z => mem_ball_zero_iff.mp (f z).2
  rcases K.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    intro z _
    by_contra hz
    have hzK : z ∈ K := hz
    rw [hempty] at hzK
    exact hzK
  · obtain ⟨z0, hz0, hmax⟩ := hKc.exists_isMaxOn hne hcont.continuousOn
    have h0 := hlt z0
    have hnn : 0 ≤ ‖(f z0 : ℂ)‖ := norm_nonneg _
    refine ⟨(1 - ‖(f z0 : ℂ)‖) / 2, by linarith, by linarith, ?_⟩
    intro z hz
    by_contra hzA
    have hzK : z ∈ K := hzA
    have hle := isMaxOn_iff.mp hmax z hzK
    linarith
