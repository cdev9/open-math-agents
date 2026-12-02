import OMAStatements.S_mo_478459
import Mathlib

namespace OMA.Aux478459

open OMA.S_mo_478459

open Classical in
lemma count_succ (K N T : ℕ) (x : Position N) :
    count K N (T + 1) x = ∑ y : Position N, if close K x y then count K N T y else 0 := by
  first
    | rfl
    | rw [count]
    | simp [count]

lemma count_zero (K N : ℕ) (x : Position N) : count K N 0 x = 1 := by
  first
    | rfl
    | rw [count]
    | simp [count]

def Steps (K N T : ℕ) (f : Fin (T + 1) → Position N) : Prop :=
  ∀ i : Fin T, close K (f i.castSucc) (f i.succ)

def consP {N T : ℕ} (x : Position N) (g : Fin (T + 1) → Position N) :
    Fin (T + 2) → Position N :=
  Fin.cons (α := fun _ => Position N) x g

lemma consP_zero {N T : ℕ} (x : Position N) (g : Fin (T + 1) → Position N) :
    consP x g 0 = x := by
  unfold consP
  exact Fin.cons_zero (α := fun _ => Position N) x g

lemma consP_succ {N T : ℕ} (x : Position N) (g : Fin (T + 1) → Position N) (j : Fin (T + 1)) :
    consP x g j.succ = g j := by
  unfold consP
  exact Fin.cons_succ (α := fun _ => Position N) x g j

lemma consP_self {N T : ℕ} (f : Fin (T + 2) → Position N) :
    consP (f 0) (fun j => f j.succ) = f := by
  funext i
  rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, h⟩
  · rw [h]; exact consP_zero _ _
  · rw [h]; exact consP_succ _ _ j

open Classical in
noncomputable def A (K N T : ℕ) (x : Position N) : Finset (Fin (T + 1) → Position N) :=
  Finset.univ.filter (fun f => f 0 = x ∧ Steps K N T f)

open Classical in
noncomputable def B (K N T : ℕ) (x : Position N) : Finset (Fin (T + 1) → Position N) :=
  Finset.univ.filter (fun g => close K x (g 0) ∧ Steps K N T g)

open Classical in
lemma mem_A (K N T : ℕ) (x : Position N) (f : Fin (T + 1) → Position N) :
    f ∈ A K N T x ↔ f 0 = x ∧ Steps K N T f := by
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
lemma mem_B (K N T : ℕ) (x : Position N) (g : Fin (T + 1) → Position N) :
    g ∈ B K N T x ↔ close K x (g 0) ∧ Steps K N T g := by
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]

lemma card_A_succ (K N T : ℕ) (x : Position N) :
    (A K N (T + 1) x).card = (B K N T x).card := by
  apply Finset.card_bij (fun f _ => (fun j : Fin (T + 1) => f j.succ))
  · intro f hf
    rw [mem_A] at hf
    rw [mem_B]
    obtain ⟨h0, hS⟩ := hf
    refine ⟨?_, ?_⟩
    · have h1 := hS 0
      rw [Fin.castSucc_zero, h0] at h1
      exact h1
    · intro i
      have h1 := hS i.succ
      rw [← Fin.succ_castSucc] at h1
      exact h1
  · intro f hf f' hf' h
    rw [mem_A] at hf hf'
    have h' : (fun j : Fin (T + 1) => f j.succ) = (fun j : Fin (T + 1) => f' j.succ) := h
    calc f = consP (f 0) (fun j => f j.succ) := (consP_self f).symm
      _ = consP (f' 0) (fun j => f' j.succ) := by rw [h', hf.1, hf'.1]
      _ = f' := consP_self f'
  · intro g hg
    rw [mem_B] at hg
    have hmem : consP x g ∈ A K N (T + 1) x := by
      rw [mem_A]
      refine ⟨consP_zero _ _, ?_⟩
      intro i
      rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, h⟩
      · rw [h, Fin.castSucc_zero, consP_zero, consP_succ]
        exact hg.1
      · rw [h, ← Fin.succ_castSucc, consP_succ, consP_succ]
        exact hg.2 j
    refine ⟨consP x g, hmem, ?_⟩
    funext j
    exact consP_succ x g j

open Classical in
lemma card_B (K N T : ℕ) (x : Position N) :
    (B K N T x).card = ∑ y : Position N, if close K x y then (A K N T y).card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g : Fin (T + 1) → Position N => g 0)
    (s := B K N T x) (t := Finset.univ) (fun g _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs with h
  · congr 1
    ext g
    rw [Finset.mem_filter, mem_A, mem_B]
    constructor
    · rintro ⟨⟨_, hS⟩, h0⟩
      exact ⟨h0, hS⟩
    · rintro ⟨h0, hS⟩
      exact ⟨⟨by rw [h0]; exact h, hS⟩, h0⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g hg h0
    rw [mem_B] at hg
    apply h
    rw [← h0]
    exact hg.1

lemma card_A (K N : ℕ) : ∀ (T : ℕ) (x : Position N), (A K N T x).card = count K N T x := by
  intro T
  induction T with
  | zero =>
    intro x
    have h1 : A K N 0 x = {fun _ => x} := by
      ext f
      rw [mem_A, Finset.mem_singleton]
      constructor
      · rintro ⟨h0, -⟩
        funext i
        have hi : i = 0 := by
          first
            | exact Fin.eq_zero i
            | exact Fin.fin_one_eq_zero i
            | (apply Fin.ext; have h2 := i.isLt; simp; omega)
        rw [hi]
        exact h0
      · intro h
        rw [h]
        exact ⟨rfl, fun i => i.elim0⟩
    rw [h1, Finset.card_singleton, count_zero]
  | succ T ih =>
    intro x
    rw [card_A_succ, card_B, count_succ]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [ih y]

lemma lip_iff (K N T : ℕ) (f : Fin (T + 1) → Position N) :
    (∀ i j : Fin (T + 1), |(f j : ℤ) - (f i : ℤ)| ≤
      (K : ℤ) * |(j.val : ℤ) - (i.val : ℤ)|) ↔ Steps K N T f := by
  constructor
  · intro h i
    have h1 := h i.castSucc i.succ
    have e : |((i.succ : Fin (T + 1)).val : ℤ) - ((i.castSucc : Fin (T + 1)).val : ℤ)| = 1 := by
      simp
    rw [e, mul_one] at h1
    exact h1
  · intro hS
    have key : ∀ d : ℕ, ∀ i j : Fin (T + 1), j.val = i.val + d →
        |(f j : ℤ) - (f i : ℤ)| ≤ (K : ℤ) * (d : ℤ) := by
      intro d
      induction d with
      | zero =>
        intro i j hij
        have hji : j = i := Fin.ext (by omega)
        rw [hji]
        simp
      | succ d ih =>
        intro i j hij
        have hlt : i.val + d < T := by
          have h2 := j.isLt
          omega
        obtain rfl : j = Fin.succ ⟨i.val + d, hlt⟩ :=
          Fin.ext (show j.val = i.val + d + 1 by omega)
        have h1 := ih i (Fin.castSucc ⟨i.val + d, hlt⟩) rfl
        have h2 : |(f (Fin.succ ⟨i.val + d, hlt⟩) : ℤ) -
            (f (Fin.castSucc ⟨i.val + d, hlt⟩) : ℤ)| ≤ (K : ℤ) := hS ⟨i.val + d, hlt⟩
        have h3 := abs_sub_le (f (Fin.succ ⟨i.val + d, hlt⟩) : ℤ)
          (f (Fin.castSucc ⟨i.val + d, hlt⟩) : ℤ) (f i : ℤ)
        have e3 : (K : ℤ) * ((d + 1 : ℕ) : ℤ) = (K : ℤ) * (d : ℤ) + K := by
          push_cast
          ring
        rw [e3]
        linarith
    intro i j
    rcases le_total i.val j.val with hle | hle
    · have h1 := key (j.val - i.val) i j (by omega)
      have e : |(j.val : ℤ) - (i.val : ℤ)| = ((j.val - i.val : ℕ) : ℤ) := by
        rw [abs_of_nonneg (by omega)]
        omega
      rw [e]
      exact h1
    · have h1 := key (i.val - j.val) j i (by omega)
      have e : |(j.val : ℤ) - (i.val : ℤ)| = ((i.val - j.val : ℕ) : ℤ) := by
        rw [abs_of_nonpos (by omega)]
        omega
      rw [e, abs_sub_comm]
      exact h1

end OMA.Aux478459

open OMA.S_mo_478459 OMA.Aux478459 in
open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_478459.main := by
  intro T K N
  show Nat.card {f : Fin (T + 1) → Position N // f 0 = zeroPosition N ∧
    ∀ i j : Fin (T + 1), |(f j : ℤ) - (f i : ℤ)| ≤
      (K : ℤ) * |(j.val : ℤ) - (i.val : ℤ)|} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_A K N T (zeroPosition N)]
  congr 1
  ext f
  rw [Finset.mem_filter, mem_A, lip_iff]
  simp
