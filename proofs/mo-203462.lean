import OMAStatements.S_mo_203462
import Mathlib

namespace OMA.Aux203462

open MvPolynomial

lemma sep {K : Type} [Field K] (u v : Fin 3 → K) (hv : v ≠ 0) (h : ∀ c : K, u ≠ c • v) :
    ∃ l : MvPolynomial (Fin 3) K, l.IsHomogeneous 1 ∧ eval v l = 0 ∧ eval u l ≠ 0 := by
  obtain ⟨b, hb⟩ : ∃ b, v b ≠ 0 := by
    by_contra hcon
    apply hv
    funext b
    by_contra hb
    exact hcon ⟨b, hb⟩
  by_contra hno
  apply h (u b / v b)
  funext c
  have hl : (C (v b) * X c - C (v c) * X b : MvPolynomial (Fin 3) K).IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  have h0 : eval v (C (v b) * X c - C (v c) * X b : MvPolynomial (Fin 3) K) = 0 := by
    simp
    ring
  have h1 : eval u (C (v b) * X c - C (v c) * X b : MvPolynomial (Fin 3) K) = 0 := by
    by_contra hne
    exact hno ⟨_, hl, h0, hne⟩
  simp at h1
  show u c = u b / v b * v c
  rw [div_mul_eq_mul_div, eq_div_iff hb]
  linear_combination h1

end OMA.Aux203462

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_203462.main := by
  intro K _ d m hm p hp0 hpp y
  have hl : ∀ i j : Fin m, ∃ l : MvPolynomial (Fin 3) K, l.IsHomogeneous 1 ∧
      (i ≠ j → eval (p j) l = 0 ∧ eval (p i) l ≠ 0) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨X 0, isHomogeneous_X _ _, fun h => absurd hij h⟩
    · obtain ⟨l, h1, h2, h3⟩ := OMA.Aux203462.sep (p i) (p j) (hp0 j) (hpp i j hij)
      exact ⟨l, h1, fun _ => ⟨h2, h3⟩⟩
  choose l hlh hl2 using hl
  have hL : ∀ i : Fin m, ∃ L : MvPolynomial (Fin 3) K, L.IsHomogeneous 1 ∧ eval (p i) L ≠ 0 := by
    intro i
    obtain ⟨b, hb⟩ : ∃ b, p i b ≠ 0 := by
      by_contra hcon
      apply hp0 i
      funext b
      by_contra hb
      exact hcon ⟨b, hb⟩
    exact ⟨X b, isHomogeneous_X _ _, by simpa using hb⟩
  choose L hLh hL2 using hL
  obtain ⟨F, hF⟩ : ∃ F : Fin m → MvPolynomial (Fin 3) K,
      ∀ i, F i = L i ^ (d + 1 - m) * ∏ j ∈ Finset.univ.erase i, l i j := ⟨_, fun _ => rfl⟩
  have hFh : ∀ i, (F i).IsHomogeneous d := by
    intro i
    have h1 := ((hLh i).pow (d + 1 - m)).mul
      (IsHomogeneous.prod (Finset.univ.erase i) (fun j => l i j) (fun _ => 1)
        (fun j _ => hlh i j))
    have hdeg : 1 * (d + 1 - m) + ∑ j ∈ Finset.univ.erase i, 1 = d := by
      have hi := i.isLt
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    rw [hdeg] at h1
    rw [hF]
    exact h1
  have hFne : ∀ i, eval (p i) (F i) ≠ 0 := by
    intro i
    rw [hF, map_mul, map_pow, map_prod]
    apply mul_ne_zero (pow_ne_zero _ (hL2 i))
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact (hl2 i j (Finset.ne_of_mem_erase hj).symm).2
  have hFz : ∀ i k, i ≠ k → eval (p k) (F i) = 0 := by
    intro i k hik
    rw [hF, map_mul, map_prod]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩)
    exact (hl2 i k hik).1
  refine ⟨∑ i, C (y i / eval (p i) (F i)) * F i, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro i _
    exact (hFh i).C_mul _
  · intro k
    rw [map_sum, Finset.sum_eq_single k]
    · rw [map_mul, eval_C, div_mul_cancel₀ _ (hFne k)]
    · intro i _ hik
      rw [map_mul, hFz i k hik, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
