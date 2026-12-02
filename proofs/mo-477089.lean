import OMAStatements.S_mo_477089
import Mathlib

namespace OMA.Aux477089
open OMA.S_mo_477089

def Lat (m : ℤ) : AddSubgroup (ℤ × ℤ) where
  carrier := {z | m ∣ z.1 + 2 * z.2}
  add_mem' := by
    intro a b ha hb
    show m ∣ (a + b).1 + 2 * (a + b).2
    have h : (a + b).1 + 2 * (a + b).2 = (a.1 + 2 * a.2) + (b.1 + 2 * b.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    rw [h]
    exact dvd_add ha hb
  zero_mem' := by
    show m ∣ (0 : ℤ × ℤ).1 + 2 * (0 : ℤ × ℤ).2
    simp
  neg_mem' := by
    intro a ha
    show m ∣ (-a).1 + 2 * (-a).2
    have h : (-a).1 + 2 * (-a).2 = -(a.1 + 2 * a.2) := by
      simp only [Prod.fst_neg, Prod.snd_neg]; ring
    rw [h]
    exact (dvd_neg).mpr ha

theorem mem_Lat (m : ℤ) (z : ℤ × ℤ) : z ∈ Lat m ↔ m ∣ z.1 + 2 * z.2 := Iff.rfl

theorem inj5 : ∀ b ∈ plus, ∀ b' ∈ plus,
    (b.1 + 2 * b.2) % 5 = (b'.1 + 2 * b'.2) % 5 → b = b' := by decide

theorem surj5 : ∀ r : Fin 5, ∃ b ∈ plus, (b.1 + 2 * b.2) % 5 = ((r.val : ℕ) : ℤ) := by decide

theorem inj7 : ∀ b ∈ rosette, ∀ b' ∈ rosette,
    (b.1 + 2 * b.2) % 7 = (b'.1 + 2 * b'.2) % 7 → b = b' := by decide

theorem surj7 : ∀ r : Fin 7, ∃ b ∈ rosette, (b.1 + 2 * b.2) % 7 = ((r.val : ℕ) : ℤ) := by
  decide

theorem tile5 (z : ℤ × ℤ) :
    ∃! q : (ℤ × ℤ) × (ℤ × ℤ), q.1 ∈ Lat 5 ∧ q.2 ∈ plus ∧ q.1 + q.2 = z := by
  have hlt : ((z.1 + 2 * z.2) % 5).toNat < 5 := by omega
  obtain ⟨b, hb, hbr⟩ := surj5 ⟨_, hlt⟩
  have hbr' : (b.1 + 2 * b.2) % 5 = (((z.1 + 2 * z.2) % 5).toNat : ℤ) := hbr
  refine ⟨(z - b, b), ⟨?_, hb, sub_add_cancel z b⟩, ?_⟩
  · rw [mem_Lat]
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega
  · rintro ⟨a, b'⟩ ⟨ha, hb', hab⟩
    have hb'eq : b' = b := by
      apply inj5 b' hb' b hb
      have ha2 : (5 : ℤ) ∣ a.1 + 2 * a.2 := ha
      have h1 : a.1 + b'.1 = z.1 := by
        have h := congrArg Prod.fst hab
        simpa using h
      have h2 : a.2 + b'.2 = z.2 := by
        have h := congrArg Prod.snd hab
        simpa using h
      omega
    have ha' : a = z - b' := eq_sub_of_add_eq hab
    rw [ha', hb'eq]

theorem tile7 (z : ℤ × ℤ) :
    ∃! q : (ℤ × ℤ) × (ℤ × ℤ), q.1 ∈ Lat 7 ∧ q.2 ∈ rosette ∧ q.1 + q.2 = z := by
  have hlt : ((z.1 + 2 * z.2) % 7).toNat < 7 := by omega
  obtain ⟨b, hb, hbr⟩ := surj7 ⟨_, hlt⟩
  have hbr' : (b.1 + 2 * b.2) % 7 = (((z.1 + 2 * z.2) % 7).toNat : ℤ) := hbr
  refine ⟨(z - b, b), ⟨?_, hb, sub_add_cancel z b⟩, ?_⟩
  · rw [mem_Lat]
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega
  · rintro ⟨a, b'⟩ ⟨ha, hb', hab⟩
    have hb'eq : b' = b := by
      apply inj7 b' hb' b hb
      have ha2 : (7 : ℤ) ∣ a.1 + 2 * a.2 := ha
      have h1 : a.1 + b'.1 = z.1 := by
        have h := congrArg Prod.fst hab
        simpa using h
      have h2 : a.2 + b'.2 = z.2 := by
        have h := congrArg Prod.snd hab
        simpa using h
      omega
    have ha' : a = z - b' := eq_sub_of_add_eq hab
    rw [ha', hb'eq]

end OMA.Aux477089

open OMA.Aux477089 in
theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  exact ⟨⟨Lat 5, tile5⟩, ⟨Lat 7, tile7⟩⟩
