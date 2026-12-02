import OMAStatements.S_mo_324534
import Mathlib

namespace OMA.Aux324534

def V (g k : ℕ) : ℤ := if k % g = 0 then 1 else if k % g = 1 then -1 else 0

lemma V_period (g k : ℕ) : V g (k + g) = V g k := by
  simp [V, Nat.add_mod_right]

lemma V_base (g : ℕ) (hg : 2 ≤ g) : ∑ s ∈ Finset.range g, V g s = 0 := by
  have h : ∀ s ∈ Finset.range g,
      V g s = (if s = 0 then (1 : ℤ) else 0) + (if s = 1 then (-1 : ℤ) else 0) := by
    intro s hs
    have hlt := Finset.mem_range.mp hs
    unfold V
    rw [Nat.mod_eq_of_lt hlt]
    by_cases h0 : s = 0
    · subst h0
      simp
    · by_cases h1 : s = 1
      · subst h1
        simp
      · simp [h0, h1]
  have h0 : 0 ∈ Finset.range g := Finset.mem_range.mpr (by omega)
  have h1 : 1 ∈ Finset.range g := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', h0, h1]

lemma V_window (g : ℕ) (hg : 2 ≤ g) : ∀ c : ℕ, ∑ s ∈ Finset.range g, V g (c + s) = 0 := by
  intro c
  induction c with
  | zero => simpa using V_base g hg
  | succ c ih =>
    have h1 : ∑ s ∈ Finset.range (g + 1), V g (c + s)
        = ∑ s ∈ Finset.range g, V g (c + s) + V g (c + g) :=
      Finset.sum_range_succ (fun s => V g (c + s)) g
    have h2 : ∑ s ∈ Finset.range (g + 1), V g (c + s)
        = ∑ s ∈ Finset.range g, V g (c + (s + 1)) + V g (c + 0) :=
      Finset.sum_range_succ' (fun s => V g (c + s)) g
    have h3 : V g (c + g) = V g c := V_period g c
    have h4 : ∑ s ∈ Finset.range g, V g (c + 1 + s)
        = ∑ s ∈ Finset.range g, V g (c + (s + 1)) := by
      refine Finset.sum_congr rfl ?_
      intro s _
      have e : c + 1 + s = c + (s + 1) := by omega
      rw [e]
    have h5 : V g (c + 0) = V g c := rfl
    rw [h4]
    linarith

lemma V_multi (g : ℕ) (hg : 2 ≤ g) :
    ∀ (q c : ℕ), ∑ t ∈ Finset.range (g * q), V g (c + t) = 0 := by
  intro q
  induction q with
  | zero =>
    intro c
    simp
  | succ q ih =>
    intro c
    rw [Nat.mul_succ, Finset.sum_range_add, ih c, zero_add]
    have h : ∑ x ∈ Finset.range g, V g (c + (g * q + x))
        = ∑ x ∈ Finset.range g, V g (c + g * q + x) := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Nat.add_assoc]
    rw [h]
    exact V_window g hg (c + g * q)

end OMA.Aux324534

open OMA.Aux324534 OMA.S_mo_324534

theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw hwn hgcd
  have hn : 0 < n := by omega
  have hg2 : 2 ≤ Nat.gcd n w := hgcd
  have hgn : Nat.gcd n w ∣ n := Nat.gcd_dvd_left n w
  have hgw : Nat.gcd n w ∣ w := Nat.gcd_dvd_right n w
  generalize Nat.gcd n w = g at hg2 hgn hgw
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => V g j.val, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 ⟨0, hn⟩
    simp [V] at h1
  · funext i
    show ∑ j, cyclicBand n w i j * V g j.val = 0
    have hmem : ∀ j : Fin n, (∃ t < w, (i.val + t) % n = j.val) ↔
        j ∈ (Finset.range w).image
          (fun t => (⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
      intro j
      rw [Finset.mem_image]
      constructor
      · rintro ⟨t, ht, he⟩
        exact ⟨t, Finset.mem_range.mpr ht, Fin.ext he⟩
      · rintro ⟨t, ht, he⟩
        exact ⟨t, Finset.mem_range.mp ht, congrArg Fin.val he⟩
    have hterm : ∀ j : Fin n, cyclicBand n w i j * V g j.val
        = if j ∈ (Finset.range w).image
            (fun t => (⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n)) then V g j.val else 0 := by
      intro j
      unfold cyclicBand
      simp only [Matrix.of_apply]
      by_cases hj : ∃ t < w, (i.val + t) % n = j.val
      · rw [if_pos hj, if_pos ((hmem j).mp hj), one_mul]
      · rw [if_neg hj, if_neg (fun h => hj ((hmem j).mpr h)), zero_mul]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_image]
    · obtain ⟨q, hq⟩ := hgw
      have h5 : ∀ t ∈ Finset.range w,
          V g ((⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n)).val = V g (i.val + t) := by
        intro t _
        show V g ((i.val + t) % n) = V g (i.val + t)
        unfold V
        rw [Nat.mod_mod_of_dvd _ hgn]
      rw [Finset.sum_congr rfl h5, hq]
      exact V_multi g hg2 q i.val
    · intro x hx y hy hxy
      have hx' := Finset.mem_range.mp hx
      have hy' := Finset.mem_range.mp hy
      have he : (i.val + x) % n = (i.val + y) % n := congrArg Fin.val hxy
      have hmod : x ≡ y [MOD n] := Nat.ModEq.add_left_cancel' i.val he
      exact hmod.eq_of_lt_of_lt (by omega) (by omega)
