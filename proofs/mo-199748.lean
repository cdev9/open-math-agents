import OMAStatements.S_mo_199748
import Mathlib

namespace OMA.Aux199748

open OMA.S_mo_199748

def conj {P : Type} : List (Form P) → Form P
  | [] => Form.neg Form.fls
  | φ :: l => Form.and φ (conj l)

lemma sat_conj {K P : Type} (R : K → K → Prop) (V : P → K → Prop) (l : List (Form P)) (w : K) :
    Sat R V (conj l) w ↔ ∀ φ ∈ l, Sat R V φ w := by
  induction l with
  | nil => simp [conj, Sat]
  | cons φ l ih => simp [conj, Sat, ih]

lemma forth {K P : Type} [Finite K] (R : K → K → Prop) (V : P → K → Prop) (u v u' : K)
    (huv : ∀ φ : Form P, Sat R V φ u ↔ Sat R V φ v) (hR : R u u') :
    ∃ v', R v v' ∧ ∀ φ : Form P, Sat R V φ u' ↔ Sat R V φ v' := by
  by_contra hcon
  have hcon' : ∀ v', R v v' → ∃ φ : Form P, ¬ (Sat R V φ u' ↔ Sat R V φ v') := by
    intro v' hv
    by_contra h
    exact hcon ⟨v', hv, fun φ => by
      by_contra h2
      exact h ⟨φ, h2⟩⟩
  have hψ : ∀ v' : K, ∃ ψ : Form P, Sat R V ψ u' ∧ (R v v' → ¬ Sat R V ψ v') := by
    intro v'
    by_cases hv : R v v'
    · obtain ⟨φ, hφ⟩ := hcon' v' hv
      by_cases h1 : Sat R V φ u'
      · exact ⟨φ, h1, fun _ h2 => hφ ⟨fun _ => h2, fun _ => h1⟩⟩
      · refine ⟨Form.neg φ, ?_, fun _ h2 => ?_⟩
        · simp only [Sat]
          exact h1
        · simp only [Sat] at h2
          exact hφ ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    · refine ⟨Form.neg Form.fls, ?_, fun h => absurd h hv⟩
      simp [Sat]
  choose ψ hψ1 hψ2 using hψ
  haveI := Fintype.ofFinite K
  obtain ⟨χ, hχ⟩ : ∃ χ : Form P, χ = conj ((Finset.univ : Finset K).toList.map ψ) := ⟨_, rfl⟩
  have hχu : Sat R V χ u' := by
    rw [hχ, sat_conj]
    intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨w, _, rfl⟩ := hφ
    exact hψ1 w
  have hχv : ∀ w', R v w' → ¬ Sat R V χ w' := by
    intro w' hw' hsat
    rw [hχ, sat_conj] at hsat
    exact hψ2 w' hw' (hsat (ψ w')
      (List.mem_map.mpr ⟨w', Finset.mem_toList.mpr (Finset.mem_univ w'), rfl⟩))
  have hbox : Sat R V (Form.box (Form.neg χ)) v := by
    simp only [Sat]
    exact hχv
  have hboxu := (huv _).mpr hbox
  simp only [Sat] at hboxu
  exact hboxu u' hR hχu

lemma back {K : Type} (s : Setoid K) (R : K → K → Prop)
    (hforth : ∀ u v u' : K, s.r u v → R u u' → ∃ v', R v v' ∧ s.r u' v')
    (φ : Form (Quotient s)) : ∀ u v : K, s.r u v →
      (Sat R (fun p w => Quotient.mk s w = p) φ u ↔
        Sat R (fun p w => Quotient.mk s w = p) φ v) := by
  induction φ with
  | var p =>
    intro u v huv
    simp only [Sat]
    rw [@Quotient.sound K s u v huv]
  | fls =>
    intro u v _
    simp only [Sat]
  | neg φ ih =>
    intro u v huv
    simp only [Sat]
    rw [ih u v huv]
  | and φ ψ ih1 ih2 =>
    intro u v huv
    simp only [Sat]
    rw [ih1 u v huv, ih2 u v huv]
  | box φ ih =>
    intro u v huv
    simp only [Sat]
    constructor
    · intro h v' hv'
      obtain ⟨u', hu', hs'⟩ := hforth v u v' (s.iseqv.symm huv) hv'
      exact (ih u' v' (s.iseqv.symm hs')).mp (h u' hu')
    · intro h u' hu'
      obtain ⟨v', hv', hs'⟩ := hforth u v u' huv hu'
      exact (ih u' v' hs').mpr (h v' hv')

end OMA.Aux199748

open OMA.S_mo_199748 OMA.Aux199748 in
theorem OMA.solution : type_of% @OMA.S_mo_199748.main := by
  intro K _ R hrefl s
  unfold Tame
  constructor
  · rintro ⟨P, _, V, hs⟩ u v u' huv hR
    obtain ⟨v', hv', hφ⟩ := forth R V u v u' ((hs u v).mp huv) hR
    exact ⟨v', hv', (hs u' v').mpr hφ⟩
  · intro hforth
    refine ⟨Quotient s, inferInstance, fun p w => Quotient.mk s w = p, ?_⟩
    intro u v
    constructor
    · intro huv φ
      exact back s R hforth φ u v huv
    · intro h
      have h0 : Sat R (fun p w => Quotient.mk s w = p) (Form.var (Quotient.mk s u)) u := by
        simp only [Sat]
      have h1 := (h (Form.var (Quotient.mk s u))).mp h0
      simp only [Sat] at h1
      exact s.iseqv.symm (@Quotient.exact K s v u h1)
