import OMAStatements.S_mo_481641
import Mathlib

namespace OMA.Aux481641

open OMA.S_mo_481641

lemma sumsq (k : ℕ) (F G : Finset (Fin (k + 1))) (hF : F.Nonempty) (hFG : F ⊆ G) :
    ∑ i, (bary F i - bary G i) ^ 2 = 1 / (F.card : ℝ) - 1 / (G.card : ℝ) := by
  have ha : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hF.card_pos)
  have hb : (G.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hF.mono hFG).card_pos)
  have h1 : ∀ i, (bary F i - bary G i) ^ 2
      = (if i ∈ F then (1 / (F.card : ℝ)) ^ 2 - 2 * (1 / (F.card : ℝ)) * (1 / (G.card : ℝ)) else 0)
        + (if i ∈ G then (1 / (G.card : ℝ)) ^ 2 else 0) := by
    intro i
    unfold bary
    by_cases hi : i ∈ F
    · have hG := hFG hi
      simp only [if_pos hi, if_pos hG]
      ring
    · by_cases hG : i ∈ G
      · simp only [if_neg hi, if_pos hG]
        ring
      · simp only [if_neg hi, if_neg hG]
        ring
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  field_simp <;> ring

end OMA.Aux481641

open OMA.S_mo_481641 OMA.Aux481641 in
theorem OMA.solution : type_of% @OMA.S_mo_481641.main := by
  intro k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hkk : (0 : ℝ) < (k : ℝ) * (k + 1) := mul_pos (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro F G hF hFG
    have ha : 1 ≤ F.card := hF.card_pos
    have hab : F.card < G.card := Finset.card_lt_card hFG
    have hbk : G.card ≤ k + 1 := by
      have h := Finset.card_le_univ G
      rwa [Fintype.card_fin] at h
    have ha' : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast ha
    have hab' : (F.card : ℝ) + 1 ≤ (G.card : ℝ) := by exact_mod_cast hab
    have hbk' : (G.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hbk
    have hapos : (0 : ℝ) < (F.card : ℝ) := by linarith
    have hbpos : (0 : ℝ) < (G.card : ℝ) := by linarith
    unfold edgeLen
    rw [sumsq k F G hF hFG.subset]
    constructor
    · rw [one_div, ← Real.sqrt_inv]
      apply Real.sqrt_le_sqrt
      have e : 1 / (F.card : ℝ) - 1 / (G.card : ℝ)
          = ((G.card : ℝ) - F.card) / ((F.card : ℝ) * G.card) := by
        rw [div_sub_div _ _ hapos.ne' hbpos.ne']
        congr 1
        ring
      rw [e, inv_eq_one_div, div_le_div_iff₀ hkk (mul_pos hapos hbpos)]
      have hak : (F.card : ℝ) ≤ k := by linarith
      have h1 : (F.card : ℝ) * G.card ≤ (k : ℝ) * (k + 1) :=
        mul_le_mul hak hbk' hbpos.le (by linarith)
      have h2 : (0 : ℝ) ≤ ((G.card : ℝ) - F.card - 1) * ((k : ℝ) * (k + 1)) :=
        mul_nonneg (by linarith) hkk.le
      nlinarith
    · apply Real.sqrt_le_sqrt
      have h1 : 1 / (F.card : ℝ) ≤ 1 := by
        rw [div_le_one hapos]
        exact ha'
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / (G.card : ℝ) := one_div_le_one_div_of_le hbpos hbk'
      have h3 : (k : ℝ) / (k + 1) = 1 - 1 / ((k : ℝ) + 1) := by
        rw [eq_sub_iff_add_eq, ← add_div, div_self hk1]
      rw [h3]
      linarith
  · refine ⟨{0}, Finset.univ, Finset.singleton_nonempty 0, ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · intro h
      have h1 := Finset.card_le_card h
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h1
      omega
    · unfold edgeLen
      rw [sumsq k _ _ (Finset.singleton_nonempty 0) (Finset.subset_univ _)]
      congr 1
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
      push_cast
      rw [div_sub_div _ _ one_ne_zero hk1]
      congr 1 <;> ring
  · have hcard : (Finset.univ.erase (0 : Fin (k + 1))).card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
      omega
    have hne : (Finset.univ.erase (0 : Fin (k + 1))).Nonempty := by
      rw [← Finset.card_pos, hcard]
      omega
    refine ⟨Finset.univ.erase 0, Finset.univ, hne, Finset.erase_ssubset (Finset.mem_univ 0), ?_⟩
    unfold edgeLen
    rw [sumsq k _ _ hne (Finset.subset_univ _), hcard, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [div_sub_div _ _ hk0 hk1]
    have e : (1 * ((k : ℝ) + 1) - (k : ℝ) * 1) / ((k : ℝ) * (k + 1)) = ((k : ℝ) * (k + 1))⁻¹ := by
      rw [inv_eq_one_div]
      congr 1
      ring
    rw [e, Real.sqrt_inv, one_div]
