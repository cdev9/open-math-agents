import OMAStatements.S_mo_323390
import Mathlib

namespace OMA.Aux323390

open OMA.S_mo_323390

lemma key (M : Circle → ℝ) (hM : Continuous M) (lo hi : ℝ) (h1 : lo < hi)
    (h2 : hi < lo + 2 * Real.pi) (hne : M (Circle.exp lo) ≠ M (Circle.exp hi)) :
    {p : ℝ | IsDoublePoint M p}.Infinite := by
  have hcont : Continuous (fun t : ℝ => M (Circle.exp t)) := hM.comp Circle.exp.continuous
  have hper : M (Circle.exp (lo + 2 * Real.pi)) = M (Circle.exp lo) := by
    rw [Circle.exp_add_two_pi]
  have hlt : min (M (Circle.exp lo)) (M (Circle.exp hi))
      < max (M (Circle.exp lo)) (M (Circle.exp hi)) := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact h
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact h
  apply Set.Infinite.mono _ (Set.Ioo_infinite hlt)
  intro c hc
  have hc1 : c ∈ Set.uIcc (M (Circle.exp lo)) (M (Circle.exp hi)) := ⟨hc.1.le, hc.2.le⟩
  have hc2 : c ∈ Set.uIcc (M (Circle.exp hi)) (M (Circle.exp (lo + 2 * Real.pi))) := by
    rw [hper, Set.uIcc_comm]
    exact hc1
  obtain ⟨t₁, ht₁, e₁⟩ :=
    intermediate_value_uIcc (f := fun t : ℝ => M (Circle.exp t)) hcont.continuousOn hc1
  obtain ⟨t₂, ht₂, e₂⟩ :=
    intermediate_value_uIcc (f := fun t : ℝ => M (Circle.exp t)) hcont.continuousOn hc2
  rw [Set.uIcc_of_le h1.le] at ht₁
  rw [Set.uIcc_of_le h2.le] at ht₂
  have hclo : c ≠ M (Circle.exp lo) := by
    intro h
    rcases min_lt_iff.mp hc.1 with h3 | h3 <;> rcases lt_max_iff.mp hc.2 with h4 | h4 <;> linarith
  have hchi : c ≠ M (Circle.exp hi) := by
    intro h
    rcases min_lt_iff.mp hc.1 with h3 | h3 <;> rcases lt_max_iff.mp hc.2 with h4 | h4 <;> linarith
  have e₁' : M (Circle.exp t₁) = c := e₁
  have e₂' : M (Circle.exp t₂) = c := e₂
  have a1 : t₁ ≠ hi := by
    rintro rfl
    exact hchi e₁'.symm
  have a2 : t₂ ≠ hi := by
    rintro rfl
    exact hchi e₂'.symm
  have a3 : t₁ ≠ lo := by
    rintro rfl
    exact hclo e₁'.symm
  have a4 : t₂ ≠ lo + 2 * Real.pi := by
    intro h
    apply hclo
    rw [← e₂', h, hper]
  have b1 : t₁ < hi := lt_of_le_of_ne ht₁.2 a1
  have b2 : hi < t₂ := lt_of_le_of_ne ht₂.1 (Ne.symm a2)
  have b3 : lo < t₁ := lt_of_le_of_ne ht₁.1 (Ne.symm a3)
  have b4 : t₂ < lo + 2 * Real.pi := lt_of_le_of_ne ht₂.2 a4
  refine ⟨Circle.exp t₁, Circle.exp t₂, ?_, e₁', e₂'⟩
  intro heq
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp heq
  have hpi := Real.pi_pos
  have hm1 : (-1 : ℝ) < m := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ -1 - m by linarith) hpi.le]
  have hm2 : (m : ℝ) < 0 := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_nonneg hcon hpi.le]
  have hm1' : (-1 : ℤ) < m := by exact_mod_cast hm1
  have hm2' : m < (0 : ℤ) := by exact_mod_cast hm2
  omega

end OMA.Aux323390

theorem OMA.solution : type_of% @OMA.S_mo_323390.main := by
  intro M hM huv
  obtain ⟨u, v, huv⟩ := huv
  have hu := Circle.exp_arg u
  have hv := Circle.exp_arg v
  have hα := Complex.arg_mem_Ioc (u : ℂ)
  have hβ := Complex.arg_mem_Ioc (v : ℂ)
  rcases lt_trichotomy (Complex.arg (u : ℂ)) (Complex.arg (v : ℂ)) with h | h | h
  · exact OMA.Aux323390.key M hM _ _ h (by linarith [hα.1, hβ.2]) (by rw [hu, hv]; exact huv)
  · exfalso
    apply huv
    have e : u = v := by
      calc u = Circle.exp (Complex.arg (u : ℂ)) := hu.symm
        _ = Circle.exp (Complex.arg (v : ℂ)) := by rw [h]
        _ = v := hv
    rw [e]
  · exact OMA.Aux323390.key M hM _ _ h (by linarith [hβ.1, hα.2])
      (by rw [hu, hv]; exact huv.symm)
