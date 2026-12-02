import OMAStatements.S_mo_369165
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_369165.main := by
  rintro ⟨g, hg⟩
  have hz1 : MemLp (fun _ : ℝ => (0:ℝ)) 2 volume := MemLp.zero'
  have hz2 : MemLp (fun _ : ℝ => (0:ℝ)) 2 (volume.restrict (Set.Ioc (0:ℝ) 1)) := MemLp.zero'
  have hone : MemLp (fun _ : ℝ => (1:ℝ)) 2 (volume.restrict (Set.Ioc (0:ℝ) 1)) := memLp_const 1
  obtain ⟨hint, hval⟩ := hg (fun _ => 0) (fun _ => 1) hz1 (fun x => rfl) hone
  have hgi : Integrable g volume := by simpa using hint
  have hR : ∫ x in Set.Ioc (0:ℝ) 1, (1:ℝ) = 1 := by simp
  have hgv : ∫ x, g x = 1 := by
    rw [← hR, ← hval]
    simp
  have hzero : ∀ s : Set ℝ, MeasurableSet s → volume s < ⊤ → ∫ x in s, g x = 0 := by
    intro s hs hfin
    have hm : MemLp (s.indicator (fun _ : ℝ => (1:ℝ))) 2 volume :=
      memLp_indicator_const 2 hs 1 (Or.inr hfin.ne)
    obtain ⟨_, hv⟩ := hg (s.indicator (fun _ => 1)) (fun _ => 0) hm (fun x => rfl) hz2
    have hv' : ∫ x, g x * (s.indicator (fun _ : ℝ => (1:ℝ)) x + 0)
        = ∫ x in Set.Ioc (0:ℝ) 1, (0:ℝ) := hv
    have e : (fun x => g x * (s.indicator (fun _ : ℝ => (1:ℝ)) x + 0)) = s.indicator g := by
      funext x
      by_cases hx : x ∈ s
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx]
    rw [e, integral_indicator hs] at hv'
    simpa using hv'
  have hae := hgi.ae_eq_zero_of_forall_setIntegral_eq_zero hzero
  have h0 : ∫ x, g x = 0 := by
    rw [integral_congr_ae hae]
    simp
  rw [hgv] at h0
  exact one_ne_zero h0
