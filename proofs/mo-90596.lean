import OMAStatements.S_mo_90596
import Mathlib

namespace OMA.Aux90596

open OMA.S_mo_90596

variable {I : Type} [Fintype I]

def ext (Ω : Option I → Option I → ℤ) (a : Arr I) : Option I → Option I → Option I → ℤ
  | some i, some j, some k => a i j k
  | some i, some j, none => u Ω a i j
  | some i, none, some k => u Ω a i k
  | none, some j, some k => u Ω a j k
  | some i, none, none => v Ω a i
  | none, some j, none => v Ω a j
  | none, none, some k => v Ω a k
  | none, none, none => w Ω a

lemma facts {Ω : Option I → Option I → ℤ} {a : Arr I} {b : Arr (Option I)}
    (h : Extends Ω a b) :
    (∀ i j, b (some i) (some j) none = u Ω a i j) ∧ (∀ i, b (some i) none none = v Ω a i) ∧
    b none none none = w Ω a := by
  obtain ⟨⟨⟨hs1, hs2⟩, hbit, hsum⟩, hext⟩ := h
  have h1 : ∀ i j, b (some i) (some j) none = u Ω a i j := by
    intro i j
    have h0 := hsum (some i) (some j)
    rw [Fintype.sum_option] at h0
    simp only [hext] at h0
    unfold u
    linarith
  have h2 : ∀ i, b (some i) none none = v Ω a i := by
    intro i
    have h0 := hsum (some i) none
    rw [Fintype.sum_option] at h0
    have e : ∀ k, b (some i) none (some k) = u Ω a i k := fun k => by rw [hs2, h1]
    simp only [e] at h0
    unfold v
    linarith
  have h3 : b none none none = w Ω a := by
    have h0 := hsum none none
    rw [Fintype.sum_option] at h0
    have e : ∀ k, b none none (some k) = v Ω a k := fun k => by rw [hs2, hs1, h2]
    simp only [e] at h0
    unfold w
    linarith
  exact ⟨h1, h2, h3⟩

lemma eq_ext {Ω : Option I → Option I → ℤ} {a : Arr I} {b : Arr (Option I)}
    (h : Extends Ω a b) : b = ext Ω a := by
  obtain ⟨h1, h2, h3⟩ := facts h
  obtain ⟨⟨⟨hs1, hs2⟩, hbit, hsum⟩, hext⟩ := h
  funext x y z
  rcases x with _ | i <;> rcases y with _ | j <;> rcases z with _ | k
  · exact h3
  · show b none none (some k) = v Ω a k
    rw [hs2, hs1, h2]
  · show b none (some j) none = v Ω a j
    rw [hs1, h2]
  · show b none (some j) (some k) = u Ω a j k
    rw [hs1, hs2, h1]
  · exact h2 i
  · show b (some i) none (some k) = u Ω a i k
    rw [hs2, h1]
  · exact h1 i j
  · exact hext i j k

end OMA.Aux90596

open OMA.S_mo_90596 OMA.Aux90596 in
theorem OMA.solution : type_of% @OMA.S_mo_90596.main := by
  intro I _ Ω a
  constructor
  · constructor
    · rintro ⟨hΩ, ⟨ha1, ha2⟩, habit, hu, hv, hw⟩
      have usymm : ∀ i j, u Ω a i j = u Ω a j i := by
        intro i j
        unfold u
        rw [hΩ (some i) (some j)]
        congr 1
        exact Finset.sum_congr rfl (fun k _ => ha1 i j k)
      refine ⟨ext Ω a, ?_⟩
      unfold Extends Compatible OMA.S_mo_90596.Sym
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun i j k => rfl⟩
      · intro x y z
        rcases x with _ | i <;> rcases y with _ | j <;> rcases z with _ | k
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact usymm i j
        · exact ha1 i j k
      · intro x y z
        rcases x with _ | i <;> rcases y with _ | j <;> rcases z with _ | k
        · rfl
        · rfl
        · rfl
        · exact usymm j k
        · rfl
        · rfl
        · rfl
        · exact ha2 i j k
      · intro x y z
        rcases x with _ | i <;> rcases y with _ | j <;> rcases z with _ | k
        · exact hw
        · exact hv k
        · exact hv j
        · exact hu j k
        · exact hv i
        · exact hu i k
        · exact hu i j
        · exact habit i j k
      · intro x y
        rw [Fintype.sum_option]
        rcases x with _ | i <;> rcases y with _ | j
        · show w Ω a + ∑ k, v Ω a k = Ω none none
          unfold w
          ring
        · show v Ω a j + ∑ k, u Ω a j k = Ω none (some j)
          rw [hΩ none (some j)]
          unfold v
          ring
        · show v Ω a i + ∑ k, u Ω a i k = Ω (some i) none
          unfold v
          ring
        · show u Ω a i j + ∑ k, a i j k = Ω (some i) (some j)
          unfold u
          ring
    · rintro ⟨b, hb⟩
      obtain ⟨h1, h2, h3⟩ := facts hb
      obtain ⟨⟨⟨hs1, hs2⟩, hbit, hsum⟩, hext⟩ := hb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x y
        rw [← hsum x y, ← hsum y x]
        exact Finset.sum_congr rfl (fun k _ => hs1 x y k)
      · show (∀ i j k, a i j k = a j i k) ∧ (∀ i j k, a i j k = a i k j)
        constructor
        · intro i j k
          rw [← hext, ← hext]
          exact hs1 _ _ _
        · intro i j k
          rw [← hext, ← hext]
          exact hs2 _ _ _
      · intro i j k
        rw [← hext]
        exact hbit _ _ _
      · intro i j
        rw [← h1]
        exact hbit _ _ _
      · intro i
        rw [← h2]
        exact hbit _ _ _
      · rw [← h3]
        exact hbit _ _ _
  · intro b c hb hc
    rw [eq_ext hb, eq_ext hc]
