import OMAStatements.S_mo_26961
import Mathlib

namespace OMA.Aux26961

open OMA.S_mo_26961

theorem visits_succ (L : ℕ) (p : ℕ → ℝ) (n j : ℕ) (hj : j < L) :
    visits L p (n + 1) j = (if j = 0 then 1 + (1 - p 0) * visits L p n 0
       else p (j - 1) * visits L p n (j - 1)) + (1 - p (j + 1)) * visits L p n (j + 1) := by
  show (if j < L then _ else _) = _
  rw [if_pos hj]

theorem visits_L (L : ℕ) (p : ℕ → ℝ) (n : ℕ) : visits L p n L = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    show (if L < L then _ else (0:ℝ)) = 0
    rw [if_neg (lt_irrefl L)]

theorem visits_nonneg (L : ℕ) (p : ℕ → ℝ) (hp : ∀ j < L, 0 < p j ∧ p j ≤ 1) :
    ∀ n j, 0 ≤ visits L p n j := by
  intro n
  induction n with
  | zero =>
    intro j
    exact le_refl _
  | succ n ih =>
    intro j
    by_cases hj : j < L
    · rw [visits_succ L p n j hj]
      have h2 : 0 ≤ (1 - p (j + 1)) * visits L p n (j + 1) := by
        by_cases hj1 : j + 1 < L
        · exact mul_nonneg (by linarith [(hp (j + 1) hj1).2]) (ih (j + 1))
        · have hjL : j + 1 = L := by omega
          rw [hjL, visits_L, mul_zero]
      have h1 : 0 ≤ (if j = 0 then 1 + (1 - p 0) * visits L p n 0
          else p (j - 1) * visits L p n (j - 1)) := by
        split_ifs with h0
        · have hp0 := (hp 0 (by omega)).2
          have hmul := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - p 0) (ih 0)
          linarith
        · exact mul_nonneg (hp (j - 1) (by omega)).1.le (ih (j - 1))
      linarith
    · show 0 ≤ (if j < L then _ else (0:ℝ))
      rw [if_neg hj]

end OMA.Aux26961

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_26961.main := by
  intro L p m hp hlim
  have hmL : m L = 0 := by
    have h1 : Tendsto (fun n => OMA.S_mo_26961.visits L p n L) atTop (nhds 0) := by
      have hfun : (fun n => OMA.S_mo_26961.visits L p n L) = fun _ => (0:ℝ) :=
        funext (fun n => OMA.Aux26961.visits_L L p n)
      rw [hfun]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hlim L) h1
  have hm_nonneg : ∀ j, 0 ≤ m j :=
    fun j => ge_of_tendsto' (hlim j) (fun n => OMA.Aux26961.visits_nonneg L p hp n j)
  have hshift : ∀ j, Tendsto (fun n => OMA.S_mo_26961.visits L p (n + 1) j) atTop (nhds (m j)) :=
    fun j => (Filter.tendsto_add_atTop_iff_nat 1).mpr (hlim j)
  have heq0 : 0 < L → m 0 = 1 + (1 - p 0) * m 0 + (1 - p (0 + 1)) * m (0 + 1) := by
    intro hL
    have h1 : Tendsto (fun n => OMA.S_mo_26961.visits L p (n + 1) 0) atTop
        (nhds (1 + (1 - p 0) * m 0 + (1 - p (0 + 1)) * m (0 + 1))) := by
      have hfun : (fun n => OMA.S_mo_26961.visits L p (n + 1) 0)
          = fun n => 1 + (1 - p 0) * OMA.S_mo_26961.visits L p n 0
              + (1 - p (0 + 1)) * OMA.S_mo_26961.visits L p n (0 + 1) := by
        funext n
        rw [OMA.Aux26961.visits_succ L p n 0 hL, if_pos rfl]
      rw [hfun]
      exact (tendsto_const_nhds.add ((hlim 0).const_mul _)).add ((hlim (0 + 1)).const_mul _)
    exact tendsto_nhds_unique (hshift 0) h1
  have heqS : ∀ j, j + 1 < L →
      m (j + 1) = p j * m j + (1 - p (j + 1 + 1)) * m (j + 1 + 1) := by
    intro j hj
    have h1 : Tendsto (fun n => OMA.S_mo_26961.visits L p (n + 1) (j + 1)) atTop
        (nhds (p j * m j + (1 - p (j + 1 + 1)) * m (j + 1 + 1))) := by
      have hfun : (fun n => OMA.S_mo_26961.visits L p (n + 1) (j + 1))
          = fun n => p j * OMA.S_mo_26961.visits L p n j
              + (1 - p (j + 1 + 1)) * OMA.S_mo_26961.visits L p n (j + 1 + 1) := by
        funext n
        rw [OMA.Aux26961.visits_succ L p n (j + 1) hj, if_neg (Nat.succ_ne_zero j),
          Nat.add_sub_cancel]
      rw [hfun]
      exact ((hlim j).const_mul _).add ((hlim (j + 1 + 1)).const_mul _)
    exact tendsto_nhds_unique (hshift (j + 1)) h1
  have hflux : ∀ j, j < L → p j * m j - (1 - p (j + 1)) * m (j + 1) = 1 := by
    intro j
    induction j with
    | zero =>
      intro hL
      have h0 := heq0 hL
      linarith
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := heqS j hj
      linarith
  intro j hj
  have hf := hflux j hj
  have hnn : 0 ≤ (1 - p (j + 1)) * m (j + 1) := by
    by_cases hj1 : j + 1 < L
    · exact mul_nonneg (by linarith [(hp (j + 1) hj1).2]) (hm_nonneg (j + 1))
    · have hjL : j + 1 = L := by omega
      rw [hjL, hmL, mul_zero]
  have hmj : m j ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hf
    linarith
  rw [eq_div_iff hmj]
  linarith
