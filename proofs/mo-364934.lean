import OMAStatements.S_mo_364934
import Mathlib

open Filter
open scoped Topology

namespace OMA.Aux364934

lemma dd_eq {α : Type*} (x y : α) (h : x = y) : OMA.S_mo_364934.discreteDist x y = 0 := by
  unfold OMA.S_mo_364934.discreteDist
  simp [h]

lemma dd_ne {α : Type*} (x y : α) (h : x ≠ y) : OMA.S_mo_364934.discreteDist x y = 1 := by
  unfold OMA.S_mo_364934.discreteDist
  simp [h]

end OMA.Aux364934

theorem OMA.solution : type_of% @OMA.S_mo_364934.main := by
  intro u hu
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    by_cases h : x =ᶠ[(u : Filter ℕ)] y
    · have hp : OMA.S_mo_364934.point u x = OMA.S_mo_364934.point u y := Quotient.sound h
      rw [OMA.Aux364934.dd_eq _ _ hp]
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [h] with n hn
      rw [OMA.Aux364934.dd_eq _ _ hn]
    · have hp : OMA.S_mo_364934.point u x ≠ OMA.S_mo_364934.point u y :=
        fun he => h (Quotient.exact he)
      rw [OMA.Aux364934.dd_ne _ _ hp]
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      rcases u.mem_or_compl_mem {n | x n = y n} with h1 | h1
      · exact absurd h1 h
      · filter_upwards [h1] with n hn
        have hn' : x n ≠ y n := hn
        rw [OMA.Aux364934.dd_ne _ _ hn']
  · intro a b
    by_cases hab : a = b
    · subst hab
      rw [OMA.Aux364934.dd_eq _ _ rfl, OMA.Aux364934.dd_eq _ _ rfl]
    · have hp : OMA.S_mo_364934.point u (fun _ => a) ≠ OMA.S_mo_364934.point u (fun _ => b) := by
        intro he
        have h1 : ∀ᶠ _ in (u : Filter ℕ), a = b := Quotient.exact he
        obtain ⟨_, hh⟩ := h1.exists
        exact hab hh
      rw [OMA.Aux364934.dd_ne _ _ hp, OMA.Aux364934.dd_ne _ _ hab]
  · refine ⟨OMA.S_mo_364934.point u id, ?_⟩
    intro a
    apply OMA.Aux364934.dd_ne
    intro he
    have h1 : ∀ᶠ n in (u : Filter ℕ), id n = a := Quotient.exact he
    have h2 : ∀ᶠ n in (u : Filter ℕ), n ≠ a := by
      have h3 : ({a} : Set ℕ)ᶜ ∈ (cofinite : Filter ℕ) :=
        (Set.finite_singleton a).compl_mem_cofinite
      have h4 := hu h3
      filter_upwards [h4] with n hn
      simpa using hn
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    exact hn2 hn1
