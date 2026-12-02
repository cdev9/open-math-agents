import OMAStatements.S_mo_243480
import Mathlib

namespace OMA.Aux243480

open OMA.S_mo_243480

lemma ind_pos {P : Prop} (h : P) : indicator P = 1 := by
  unfold indicator
  simp [h]

lemma ind_neg {P : Prop} (h : ¬ P) : indicator P = 0 := by
  unfold indicator
  simp [h]

lemma avg_sub_half (n : ℕ) : ∀ F G : List Bool → ℝ,
    avg n (fun bs => F bs - G bs / 2) = avg n F - avg n G / 2 := by
  induction n with
  | zero =>
    intro F G
    rfl
  | succ n ih =>
    intro F G
    show avg n (fun bs => ((F (true :: bs) - G (true :: bs) / 2)
        + (F (false :: bs) - G (false :: bs) / 2)) / 2)
      = avg n (fun bs => (F (true :: bs) + F (false :: bs)) / 2)
        - avg n (fun bs => (G (true :: bs) + G (false :: bs)) / 2) / 2
    rw [← ih]
    congr 1
    funext bs
    ring

lemma et (η : ℝ) (bs : List Bool) : endpt η (true :: bs) = (1 + η) * endpt η bs + η := by
  show (1 + η) * endpt η bs + (if true then η else -η) = _
  simp

lemma ef (η : ℝ) (bs : List Bool) : endpt η (false :: bs) = (1 + η) * endpt η bs - η := by
  show (1 + η) * endpt η bs + (if false then η else -η) = _
  simp
  ring

lemma step_ge (η : ℝ) (hη : 0 < η) (bs : List Bool) (hx : 1 ≤ |endpt η bs|) (b : Bool) :
    1 ≤ |endpt η (b :: bs)| := by
  rcases le_abs'.mp hx with h | h
  · rw [le_abs']
    left
    cases b
    · rw [ef]
      nlinarith
    · rw [et]
      nlinarith
  · rw [le_abs']
    right
    cases b
    · rw [ef]
      nlinarith
    · rw [et]
      nlinarith

lemma step_gt (η : ℝ) (hη : 0 < η) (bs : List Bool) (hx : 1 < |endpt η bs|) (b : Bool) :
    1 < |endpt η (b :: bs)| := by
  rcases lt_abs.mp hx with h | h
  · rw [lt_abs]
    left
    cases b
    · rw [ef]
      nlinarith
    · rw [et]
      nlinarith
  · rw [lt_abs]
    right
    cases b
    · rw [ef]
      nlinarith
    · rw [et]
      nlinarith

lemma hitge_iff (η : ℝ) (hη : 0 < η) (bs : List Bool) :
    hasHit (fun x => 1 ≤ |x|) η bs ↔ 1 ≤ |endpt η bs| := by
  induction bs with
  | nil => exact Iff.rfl
  | cons b bs ih =>
    show (1 ≤ |endpt η (b :: bs)| ∨ hasHit (fun x => 1 ≤ |x|) η bs) ↔ 1 ≤ |endpt η (b :: bs)|
    constructor
    · rintro (h | h)
      · exact h
      · exact step_ge η hη bs (ih.mp h) b
    · intro h
      exact Or.inl h

lemma hiteq_ge (η : ℝ) (hη : 0 < η) (bs : List Bool) :
    hasHit (fun x => |x| = 1) η bs → 1 ≤ |endpt η bs| := by
  induction bs with
  | nil =>
    intro h
    have h' : |(0 : ℝ)| = 1 := h
    exact le_of_eq h'.symm
  | cons b bs ih =>
    intro h
    have h' : |endpt η (b :: bs)| = 1 ∨ hasHit (fun x => |x| = 1) η bs := h
    rcases h' with h1 | h1
    · exact le_of_eq h1.symm
    · exact step_ge η hη bs (ih h1) b

lemma hit_of_eq (η : ℝ) (bs : List Bool) (h : |endpt η bs| = 1) :
    hasHit (fun x => |x| = 1) η bs := by
  cases bs with
  | nil => exact h
  | cons b bs => exact Or.inl h

lemma pointwise (η : ℝ) (hη : 0 < η) (bs : List Bool) :
    (indicator (|endpt η (true :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs)
      + indicator (|endpt η (false :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs)) / 2
    = (indicator (|endpt η (true :: bs)| = 1) + indicator (|endpt η (false :: bs)| = 1)) / 2
      - indicator (|endpt η bs| = 1) / 2 := by
  by_cases hh : hasHit (fun x => |x| = 1) η bs
  · rw [ind_neg (fun h => h.2 hh), ind_neg (fun h => h.2 hh)]
    have hx := hiteq_ge η hη bs hh
    by_cases h1 : |endpt η bs| = 1
    · rw [ind_pos h1]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h1 with hx1 | hx1
      · have ht : ¬ |endpt η (true :: bs)| = 1 := by
          rw [et, hx1, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
          rintro (h | h) <;> linarith
        have hf : |endpt η (false :: bs)| = 1 := by
          rw [ef, hx1, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
          left
          ring
        rw [ind_neg ht, ind_pos hf]
        ring
      · have ht : |endpt η (true :: bs)| = 1 := by
          rw [et, hx1, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
          right
          ring
        have hf : ¬ |endpt η (false :: bs)| = 1 := by
          rw [ef, hx1, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
          rintro (h | h) <;> linarith
        rw [ind_pos ht, ind_neg hf]
        ring
    · have hgt : 1 < |endpt η bs| := lt_of_le_of_ne hx (Ne.symm h1)
      rw [ind_neg h1, ind_neg (ne_of_gt (step_gt η hη bs hgt true)),
        ind_neg (ne_of_gt (step_gt η hη bs hgt false))]
      ring
  · have h1 : ¬ |endpt η bs| = 1 := fun h => hh (hit_of_eq η bs h)
    rw [ind_neg h1]
    have e1 : indicator (|endpt η (true :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs)
        = indicator (|endpt η (true :: bs)| = 1) := by
      by_cases h : |endpt η (true :: bs)| = 1
      · rw [ind_pos h, ind_pos ⟨h, hh⟩]
      · rw [ind_neg h, ind_neg (fun h' => h h'.1)]
    have e2 : indicator (|endpt η (false :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs)
        = indicator (|endpt η (false :: bs)| = 1) := by
      by_cases h : |endpt η (false :: bs)| = 1
      · rw [ind_pos h, ind_pos ⟨h, hh⟩]
      · rw [ind_neg h, ind_neg (fun h' => h h'.1)]
    rw [e1, e2]
    ring

end OMA.Aux243480

open OMA.S_mo_243480 OMA.Aux243480 in
theorem OMA.solution : type_of% @OMA.S_mo_243480.main := by
  intro η hη n
  constructor
  · show avg n (fun bs =>
        (indicator (|endpt η (true :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs)
          + indicator (|endpt η (false :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs)) / 2)
      = avg n (fun bs => (indicator (|endpt η (true :: bs)| = 1)
          + indicator (|endpt η (false :: bs)| = 1)) / 2)
        - avg n (fun bs => indicator (|endpt η bs| = 1)) / 2
    rw [← avg_sub_half]
    congr 1
    funext bs
    exact pointwise η hη bs
  · congr 1
    funext bs
    by_cases h : 1 ≤ |endpt η bs|
    · rw [ind_pos h, ind_pos ((hitge_iff η hη bs).mpr h)]
    · rw [ind_neg h, ind_neg (fun h' => h ((hitge_iff η hη bs).mp h'))]
