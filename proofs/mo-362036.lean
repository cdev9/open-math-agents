import OMAStatements.S_mo_362036
import Mathlib

namespace OMA.Aux362036

def sched : Fin 5 → Fin 16 → Fin 4 :=
  ![![0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3],
    ![0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3],
    ![0,1,2,3,1,0,3,2,2,3,0,1,3,2,1,0],
    ![0,1,2,3,2,3,0,1,3,2,1,0,1,0,3,2],
    ![0,1,2,3,3,2,1,0,1,0,3,2,2,3,0,1]]

set_option maxRecDepth 100000 in
lemma sched_card : ∀ d g, (Finset.univ.filter (fun p => sched d p = g)).card = 4 := by
  decide

set_option maxRecDepth 100000 in
lemma sched_unique : ∀ p q, p ≠ q →
    ∃ d, sched d p = sched d q ∧ ∀ y, sched y p = sched y q → y = d := by
  decide

lemma necessity (k : ℕ) (f : Fin k → Fin 16 → Fin 4)
    (h1 : ∀ d g, (Finset.univ.filter (fun p => f d p = g)).card = 4)
    (h2 : ∀ p q, p ≠ q → ∃! d, f d p = f d q) : k = 5 := by
  have hA : ∀ d : Fin k,
      (Finset.univ.filter (fun q : Fin 16 => q ≠ 0 ∧ f d q = f d 0)).card = 3 := by
    intro d
    have e : Finset.univ.filter (fun q : Fin 16 => q ≠ 0 ∧ f d q = f d 0)
        = (Finset.univ.filter (fun q : Fin 16 => f d q = f d 0)).erase 0 := by
      ext q
      simp [Finset.mem_erase]
    rw [e, Finset.card_erase_of_mem (by simp), h1 d (f d 0)]
  have hB : ∀ q : Fin 16,
      (Finset.univ.filter (fun d : Fin k => q ≠ 0 ∧ f d q = f d 0)).card
        = if q = 0 then 0 else 1 := by
    intro q
    by_cases hq : q = 0
    · subst hq
      simp
    · rw [if_neg hq]
      obtain ⟨d0, hd0, huniq⟩ := h2 q 0 hq
      rw [Finset.card_eq_one]
      refine ⟨d0, ?_⟩
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hd⟩
        exact huniq d hd
      · rintro rfl
        exact ⟨hq, hd0⟩
  have hsw : ∑ d : Fin k, (Finset.univ.filter (fun q : Fin 16 => q ≠ 0 ∧ f d q = f d 0)).card
      = ∑ q : Fin 16, (Finset.univ.filter (fun d : Fin k => q ≠ 0 ∧ f d q = f d 0)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  simp only [hA, hB] at hsw
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsw
  have h15 : ∑ q : Fin 16, (if q = 0 then 0 else 1) = 15 := by
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero]
  rw [h15] at hsw
  omega

end OMA.Aux362036

theorem OMA.solution : type_of% @OMA.S_mo_362036.main := by
  intro k
  constructor
  · rintro ⟨f, h1, h2⟩
    exact OMA.Aux362036.necessity k f h1 h2
  · rintro rfl
    exact ⟨OMA.Aux362036.sched, OMA.Aux362036.sched_card,
      fun p q hpq => OMA.Aux362036.sched_unique p q hpq⟩
