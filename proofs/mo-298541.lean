import OMAStatements.S_mo_298541
import Mathlib

namespace OMA.Aux298541
open OMA.S_mo_298541

theorem twist_sq (n : ℕ) (r : Bool) : twist n r * twist n r = 1 := by
  cases r
  · simp [twist]
  · ext i
    simp [twist]

theorem tt (n : ℕ) (r : Bool) (i : Fin n) : twist n r (twist n r i) = i := by
  have h := congrArg (fun σ : Equiv.Perm (Fin n) => σ i) (twist_sq n r)
  simpa using h

theorem hinv (n : ℕ) (r : Bool) (y : Twisted n r) (i : Fin n) :
    (y.val * twist n r) ((y.val * twist n r) i) = i := by
  have h := y.property
  have h2 : (y.val * twist n r) * (y.val * twist n r) = 1 := by
    calc (y.val * twist n r) * (y.val * twist n r)
        = y.val * (twist n r * y.val * twist n r) := by simp only [mul_assoc]
      _ = y.val * y.val⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel _
  have h3 := congrArg (fun σ : Equiv.Perm (Fin n) => σ i) h2
  simpa using h3

def gOf {n : ℕ} (z : Equiv.Perm (Fin n)) (hz : ∀ i, z (z i) = i) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ z i = j
  symm := ⟨by
    rintro i j ⟨hne, h⟩
    exact ⟨hne.symm, by rw [← h, hz]⟩⟩
  loopless := ⟨by
    rintro i ⟨hne, _⟩
    exact hne rfl⟩

theorem gOf_match {n : ℕ} (z : Equiv.Perm (Fin n)) (hz : ∀ i, z (z i) = i) :
    ∀ ⦃i j k⦄, (gOf z hz).Adj i j → (gOf z hz).Adj i k → j = k := by
  rintro i j k ⟨_, h1⟩ ⟨_, h2⟩
  exact h1.symm.trans h2

open Classical in
noncomputable def fOf {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : Fin n :=
  if h : ∃ j, G.Adj i j then h.choose else i

theorem fOf_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → j = k) {i j : Fin n} (h : G.Adj i j) :
    fOf G i = j := by
  have hex : ∃ j, G.Adj i j := ⟨j, h⟩
  unfold fOf
  rw [dif_pos hex]
  exact hG hex.choose_spec h

theorem fOf_not {n : ℕ} (G : SimpleGraph (Fin n)) {i : Fin n} (h : ¬ ∃ j, G.Adj i j) :
    fOf G i = i := by
  unfold fOf
  rw [dif_neg h]

theorem fOf_invol {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → j = k) : Function.Involutive (fOf G) := by
  intro i
  by_cases h : ∃ j, G.Adj i j
  · obtain ⟨j, hj⟩ := h
    rw [fOf_adj G hG hj, fOf_adj G hG hj.symm]
  · rw [fOf_not G h, fOf_not G h]

theorem fOf_spec {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → j = k) (i j : Fin n) :
    (i ≠ j ∧ fOf G i = j) ↔ G.Adj i j := by
  constructor
  · rintro ⟨hne, h⟩
    by_cases hex : ∃ j, G.Adj i j
    · obtain ⟨k, hk⟩ := hex
      rw [fOf_adj G hG hk] at h
      rw [← h]
      exact hk
    · rw [fOf_not G hex] at h
      exact absurd h hne
  · intro h
    exact ⟨G.ne_of_adj h, fOf_adj G hG h⟩

theorem fOf_gOf {n : ℕ} (z : Equiv.Perm (Fin n)) (hz : ∀ i, z (z i) = i) (i : Fin n) :
    fOf (gOf z hz) i = z i := by
  by_cases h : z i = i
  · rw [fOf_not, h]
    rintro ⟨j, hne, hj⟩
    exact hne (h.symm.trans hj)
  · exact fOf_adj _ (gOf_match z hz) ⟨fun h' => h h'.symm, rfl⟩

def toM (n : ℕ) (r : Bool) (y : Twisted n r) : Matching n :=
  Subtype.mk (gOf (y.val * twist n r) (hinv n r y)) (gOf_match _ _)

theorem toT_prop (n : ℕ) (r : Bool) (G : Matching n) :
    ((fOf_invol G.val G.property).toPerm * twist n r)⁻¹ =
      twist n r * ((fOf_invol G.val G.property).toPerm * twist n r) * twist n r := by
  have ht := twist_sq n r
  have hz : (fOf_invol G.val G.property).toPerm * (fOf_invol G.val G.property).toPerm = 1 := by
    ext i
    simp [fOf_invol G.val G.property i]
  have htinv : (twist n r)⁻¹ = twist n r := inv_eq_of_mul_eq_one_left ht
  have hzinv : ((fOf_invol G.val G.property).toPerm)⁻¹ = (fOf_invol G.val G.property).toPerm :=
    inv_eq_of_mul_eq_one_left hz
  rw [mul_inv_rev, htinv, hzinv]
  simp only [mul_assoc]
  rw [ht, mul_one]

noncomputable def toT (n : ℕ) (r : Bool) (G : Matching n) : Twisted n r :=
  Subtype.mk ((fOf_invol G.val G.property).toPerm * twist n r) (toT_prop n r G)

end OMA.Aux298541

open OMA.S_mo_298541 OMA.Aux298541 in
theorem OMA.solution : type_of% @OMA.S_mo_298541.main := by
  intro n reverse
  refine ⟨{ toFun := toM n reverse
            invFun := toT n reverse
            left_inv := ?_
            right_inv := ?_ }, fun y i j => Iff.rfl⟩
  · intro y
    apply Subtype.ext
    apply Equiv.ext
    intro i
    show fOf (gOf (y.val * twist n reverse) (hinv n reverse y)) (twist n reverse i) = y.val i
    rw [fOf_gOf]
    show y.val (twist n reverse (twist n reverse i)) = y.val i
    rw [tt]
  · intro G
    apply Subtype.ext
    ext i j
    show (i ≠ j ∧ fOf G.val (twist n reverse (twist n reverse i)) = j) ↔ G.val.Adj i j
    rw [tt]
    exact fOf_spec G.val G.property i j
