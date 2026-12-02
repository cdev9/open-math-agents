import OMAStatements.S_mo_208877
import Mathlib

namespace OMA.Aux208877

theorem w_eq (n : ℕ) :
    OMA.S_mo_208877.ω n = (Complex.exp (2 * Real.pi * Complex.I / n))⁻¹ := by
  unfold OMA.S_mo_208877.ω
  rw [← Complex.exp_neg]
  congr 1
  ring

theorem w_prim (n : ℕ) (hn : 0 < n) : IsPrimitiveRoot (OMA.S_mo_208877.ω n) n := by
  rw [w_eq]
  exact (Complex.isPrimitiveRoot_exp n hn.ne').inv

theorem w_pow (n : ℕ) (hn : 0 < n) : OMA.S_mo_208877.ω n ^ n = 1 :=
  (w_prim n hn).pow_eq_one

theorem w_norm (n : ℕ) : ‖OMA.S_mo_208877.ω n‖ = 1 := by
  unfold OMA.S_mo_208877.ω
  have e : -2 * (Real.pi : ℂ) * Complex.I / n = ((-2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

theorem w_conj (n : ℕ) : OMA.S_mo_208877.ω n * (starRingEnd ℂ) (OMA.S_mo_208877.ω n) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, w_norm]
  norm_num

theorem orth (n : ℕ) (hn : 0 < n) (t t' : Fin n) :
    ∑ s : Fin n, OMA.S_mo_208877.ω n ^ ((t : ℕ) * (s : ℕ)) *
        (starRingEnd ℂ) (OMA.S_mo_208877.ω n ^ ((t' : ℕ) * (s : ℕ))) = if t = t' then (n : ℂ) else 0 := by
  have hwc := w_conj n
  have hcw : (starRingEnd ℂ) (OMA.S_mo_208877.ω n) * OMA.S_mo_208877.ω n = 1 := by
    rw [mul_comm]
    exact hwc
  have hwn := w_pow n hn
  have hcn : (starRingEnd ℂ) (OMA.S_mo_208877.ω n) ^ n = 1 := by
    rw [← map_pow, hwn, map_one]
  have hterm : ∀ s : Fin n, OMA.S_mo_208877.ω n ^ ((t : ℕ) * (s : ℕ)) *
      (starRingEnd ℂ) (OMA.S_mo_208877.ω n ^ ((t' : ℕ) * (s : ℕ)))
      = (OMA.S_mo_208877.ω n ^ (t : ℕ) * (starRingEnd ℂ) (OMA.S_mo_208877.ω n) ^ (t' : ℕ)) ^ (s : ℕ) := by
    intro s
    rw [map_pow, pow_mul, pow_mul, ← mul_pow]
  rw [Finset.sum_congr rfl (fun s _ => hterm s)]
  by_cases h : t = t'
  · subst h
    rw [if_pos rfl]
    have h1 : OMA.S_mo_208877.ω n ^ (t : ℕ) * (starRingEnd ℂ) (OMA.S_mo_208877.ω n) ^ (t : ℕ) = 1 := by
      rw [← mul_pow, hwc, one_pow]
    simp [h1]
  · rw [if_neg h]
    have hz1 : OMA.S_mo_208877.ω n ^ (t : ℕ) * (starRingEnd ℂ) (OMA.S_mo_208877.ω n) ^ (t' : ℕ) ≠ 1 := by
      intro hz
      apply h
      apply Fin.ext
      apply (w_prim n hn).pow_inj t.isLt t'.isLt
      have h2 : OMA.S_mo_208877.ω n ^ (t : ℕ) * ((starRingEnd ℂ) (OMA.S_mo_208877.ω n) ^ (t' : ℕ) * OMA.S_mo_208877.ω n ^ (t' : ℕ))
          = OMA.S_mo_208877.ω n ^ (t' : ℕ) := by
        rw [← mul_assoc, hz, one_mul]
      rw [← mul_pow, hcw, one_pow, mul_one] at h2
      exact h2
    have hzn : (OMA.S_mo_208877.ω n ^ (t : ℕ) * (starRingEnd ℂ) (OMA.S_mo_208877.ω n) ^ (t' : ℕ)) ^ n = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (t : ℕ) n, mul_comm (t' : ℕ) n, pow_mul, pow_mul,
        hwn, hcn, one_pow, one_pow, one_mul]
    have hg := geom_sum_mul (OMA.S_mo_208877.ω n ^ (t : ℕ) * (starRingEnd ℂ) (OMA.S_mo_208877.ω n) ^ (t' : ℕ)) n
    rw [hzn, sub_self] at hg
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (OMA.S_mo_208877.ω n ^ (t : ℕ) * (starRingEnd ℂ) (OMA.S_mo_208877.ω n) ^ (t' : ℕ)) ^ i) n]
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hz1)

theorem parsevalC (n : ℕ) (hn : 0 < n) (x : Fin n → ℂ) :
    ∑ s : Fin n, OMA.S_mo_208877.dft n x s * (starRingEnd ℂ) (OMA.S_mo_208877.dft n x s)
      = (n : ℂ) * ∑ t : Fin n, x t * (starRingEnd ℂ) (x t) := by
  have h1 : ∀ s : Fin n, OMA.S_mo_208877.dft n x s * (starRingEnd ℂ) (OMA.S_mo_208877.dft n x s)
      = ∑ t : Fin n, ∑ t' : Fin n, (x t * (starRingEnd ℂ) (x t')) *
          (OMA.S_mo_208877.ω n ^ ((t : ℕ) * (s : ℕ)) * (starRingEnd ℂ) (OMA.S_mo_208877.ω n ^ ((t' : ℕ) * (s : ℕ)))) := by
    intro s
    unfold OMA.S_mo_208877.dft
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun t' _ => ?_))
    rw [map_mul, mul_comm (s : ℕ) (t : ℕ), mul_comm (s : ℕ) (t' : ℕ)]
    ring
  rw [Finset.sum_congr rfl (fun s _ => h1 s)]
  calc ∑ s : Fin n, ∑ t : Fin n, ∑ t' : Fin n, (x t * (starRingEnd ℂ) (x t')) *
          (OMA.S_mo_208877.ω n ^ ((t : ℕ) * (s : ℕ)) * (starRingEnd ℂ) (OMA.S_mo_208877.ω n ^ ((t' : ℕ) * (s : ℕ))))
      = ∑ t : Fin n, ∑ t' : Fin n, ∑ s : Fin n, (x t * (starRingEnd ℂ) (x t')) *
          (OMA.S_mo_208877.ω n ^ ((t : ℕ) * (s : ℕ)) * (starRingEnd ℂ) (OMA.S_mo_208877.ω n ^ ((t' : ℕ) * (s : ℕ)))) := by
        exact Finset.sum_comm.trans (Finset.sum_congr rfl (fun t _ => Finset.sum_comm))
    _ = ∑ t : Fin n, ∑ t' : Fin n, (x t * (starRingEnd ℂ) (x t')) *
          (if t = t' then (n : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun t' _ => ?_))
        rw [← Finset.mul_sum, orth n hn t t']
    _ = (n : ℂ) * ∑ t : Fin n, x t * (starRingEnd ℂ) (x t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.sum_eq_single t]
        · rw [if_pos rfl]
          ring
        · intro t' _ ht'
          rw [if_neg (Ne.symm ht'), mul_zero]
        · intro h
          exact absurd (Finset.mem_univ t) h

theorem parsevalR (n : ℕ) (hn : 0 < n) (x : Fin n → ℂ) :
    ∑ s : Fin n, ‖OMA.S_mo_208877.dft n x s‖ ^ 2 = (n : ℝ) * ∑ t : Fin n, ‖x t‖ ^ 2 := by
  have h := parsevalC n hn x
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

theorem part2 (n : ℕ) (hn : 0 < n) (x : Fin n → ℂ) :
    ∃ s : Fin n, Real.sqrt (∑ t, ‖x t‖ ^ 2) ≤ ‖OMA.S_mo_208877.dft n x s‖ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hle : ∑ _s : Fin n, (∑ t, ‖x t‖ ^ 2) ≤ ∑ s : Fin n, ‖OMA.S_mo_208877.dft n x s‖ ^ 2 := by
    rw [parsevalR n hn x]
    simp
  obtain ⟨s, -, hs⟩ := Finset.exists_le_of_sum_le hne hle
  exact ⟨s, Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hs⟩⟩

end OMA.Aux208877

theorem OMA.solution : type_of% @OMA.S_mo_208877.main := by
  intro n hn
  refine ⟨fun t t' => OMA.Aux208877.orth n hn t t', fun x => OMA.Aux208877.part2 n hn x, ?_⟩
  intro x hx
  obtain ⟨s, hs⟩ := OMA.Aux208877.part2 n hn x
  have h1 : ∀ t, ‖x t‖ ^ 2 = 1 := by
    intro t
    rcases hx t with h | h <;> simp [h]
  have h2 : ∑ t, ‖x t‖ ^ 2 = (n : ℝ) := by
    simp [h1]
  rw [h2] at hs
  exact ⟨s, hs⟩
