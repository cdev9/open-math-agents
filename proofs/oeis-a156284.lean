import OMAStatements.S_oeis_a156284
import Mathlib

namespace OMA.Aux156284

open OMA.S_oeis_a156284

lemma key (k p q : ℕ) (hpp : p.Prime) (hpo : Odd p) (hps : Survives p)
    (hqs : Survives q) (hlt : p < q) : p + q ≠ 2 ^ k := by
  intro h
  have hp2 := hpp.two_le
  have hp3 : 3 ≤ p := by
    rcases hpo with ⟨t, ht⟩
    omega
  have hk3 : 3 ≤ k := by
    by_contra hk
    have hk2 : k ≤ 2 := by omega
    have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk2
    omega
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [Survives] at hqs
  have := hqs k hk3 (by omega) (by omega)
  apply this
  have e : 2 ^ k - q = p := by omega
  rw [e]
  exact ⟨hpp, hps⟩

lemma eqcase (k p : ℕ) (hpp : p.Prime) (hpo : Odd p) : p + p ≠ 2 ^ k := by
  intro h
  have hp2 := hpp.two_le
  rcases hpo with ⟨t, ht⟩
  rcases k with _ | j
  · simp at h; omega
  · rw [pow_succ] at h
    have hp : p = 2 ^ j := by omega
    rcases j with _ | i
    · simp at hp; omega
    · rw [pow_succ] at hp; omega

end OMA.Aux156284

theorem OMA.solution : type_of% @OMA.S_oeis_a156284.main := by
  intro k p q hp hq
  obtain ⟨hpp, hpo, hps⟩ := hp
  obtain ⟨hqp, hqo, hqs⟩ := hq
  rcases lt_trichotomy p q with h | h | h
  · exact OMA.Aux156284.key k p q hpp hpo hps hqs h
  · subst h
    exact OMA.Aux156284.eqcase k p hpp hpo
  · rw [add_comm]
    exact OMA.Aux156284.key k q p hqp hqo hqs hps h
