import OMAStatements.S_mo_98869
import Mathlib

namespace OMA.Aux98869

theorem count_left {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G) (x : G) :
    ∑ y : G, (if x * y ∈ W then (1:ℝ) else 0) = W.card := by
  have h := Equiv.sum_comp (Equiv.mulLeft x) (fun z => if z ∈ W then (1:ℝ) else 0)
  have h2 : ∑ y : G, (if x * y ∈ W then (1:ℝ) else 0) =
      ∑ z : G, (if z ∈ W then (1:ℝ) else 0) := h
  rw [h2]
  simp

theorem count_right {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G) (y : G) :
    ∑ x : G, (if x * y ∈ W then (1:ℝ) else 0) = W.card := by
  have h := Equiv.sum_comp (Equiv.mulRight y) (fun z => if z ∈ W then (1:ℝ) else 0)
  have h2 : ∑ x : G, (if x * y ∈ W then (1:ℝ) else 0) =
      ∑ z : G, (if z ∈ W then (1:ℝ) else 0) := h
  rw [h2]
  simp

theorem payoff_const_right {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G)
    (μ : G → ℝ) (c : ℝ) :
    OMA.S_mo_98869.payoff W μ (fun _ => c) = c * W.card * ∑ x, μ x := by
  have h : ∀ x : G, ∑ y : G, μ x * c * (if x * y ∈ W then (1:ℝ) else 0) = μ x * c * W.card := by
    intro x
    rw [← Finset.mul_sum, count_left]
  show ∑ x : G, ∑ y : G, μ x * c * (if x * y ∈ W then (1:ℝ) else 0) = c * W.card * ∑ x, μ x
  simp only [h]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

theorem payoff_const_left {G : Type} [Group G] [Fintype G] [DecidableEq G] (W : Finset G)
    (ν : G → ℝ) (c : ℝ) :
    OMA.S_mo_98869.payoff W (fun _ => c) ν = c * W.card * ∑ y, ν y := by
  have h : ∀ y : G, ∑ x : G, c * ν y * (if x * y ∈ W then (1:ℝ) else 0) = c * ν y * W.card := by
    intro y
    rw [← Finset.mul_sum, count_right]
  show ∑ x : G, ∑ y : G, c * ν y * (if x * y ∈ W then (1:ℝ) else 0) = c * W.card * ∑ y, ν y
  rw [Finset.sum_comm]
  simp only [h]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem key {G : Type} [Group G] [Fintype G] [DecidableEq G] (m : (G → ℝ) →ₗ[ℝ] ℝ)
    (hinv : ∀ (g : G) (f : G → ℝ), m (fun x => f (g * x)) = m f) (f : G → ℝ) :
    m f = (∑ y, f y) * m (Pi.single 1 (1:ℝ)) := by
  have hδ : ∀ y : G, m (Pi.single y (1:ℝ)) = m (Pi.single 1 (1:ℝ)) := by
    intro y
    have h := hinv y⁻¹ (Pi.single 1 (1:ℝ))
    have e : (fun x => (Pi.single (1:G) (1:ℝ) : G → ℝ) (y⁻¹ * x)) = Pi.single y (1:ℝ) := by
      funext x
      by_cases hxy : x = y
      · subst hxy
        simp
      · have hne : y⁻¹ * x ≠ 1 := by
          intro h1
          apply hxy
          rw [inv_mul_eq_one] at h1
          exact h1.symm
        simp [Pi.single_apply, hxy, hne]
    rw [e] at h
    exact h
  have hdecomp : f = ∑ y, f y • (Pi.single y (1:ℝ) : G → ℝ) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, hδ]
  rw [Finset.sum_mul]

theorem exists_avg (G : Type) [Fintype G] : ∃ m : (G → ℝ) →ₗ[ℝ] ℝ,
    ∀ f : G → ℝ, m f = (∑ x, f x) / (Fintype.card G : ℝ) :=
  ⟨{ toFun := fun f => (∑ x, f x) / (Fintype.card G : ℝ)
     map_add' := fun f g => by
       simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
     map_smul' := fun r f => by
       simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum,
         mul_div_assoc] }, fun f => rfl⟩

end OMA.Aux98869

theorem OMA.solution : type_of% @OMA.S_mo_98869.main := by
  intro G _ _ _
  have hne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum1 : ∑ _x : G, (1:ℝ) = (Fintype.card G : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  obtain ⟨m0, hm0⟩ := OMA.Aux98869.exists_avg G
  refine ⟨⟨m0, hm0, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h := hm0 (fun _ => (1:ℝ))
    rw [h, hsum1]
    exact div_self hne
  · intro f hf
    rw [hm0]
    exact div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (Nat.cast_nonneg _)
  · intro g f
    rw [hm0, hm0]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft g) f
  · intro m hm1 hinv f
    have h1 := OMA.Aux98869.key m hinv (fun _ => (1:ℝ))
    rw [hm1, hsum1] at h1
    have hc : m (Pi.single 1 (1:ℝ)) = 1 / (Fintype.card G : ℝ) :=
      eq_div_of_mul_eq hne (by rw [mul_comm]; exact h1.symm)
    rw [OMA.Aux98869.key m hinv f, hc]
    ring
  · intro W μ ν hμ hμ1 hν hν1
    have hc : ∑ _x : G, (1 / (Fintype.card G : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    have e1 := OMA.Aux98869.payoff_const_right W μ (1 / (Fintype.card G : ℝ))
    have e2 := OMA.Aux98869.payoff_const_right W (fun _ => 1 / (Fintype.card G : ℝ))
      (1 / (Fintype.card G : ℝ))
    have e3 := OMA.Aux98869.payoff_const_left W ν (1 / (Fintype.card G : ℝ))
    rw [hμ1] at e1
    rw [hc] at e2
    rw [hν1] at e3
    exact ⟨le_of_eq (e1.trans e2.symm), le_of_eq (e2.trans e3.symm)⟩
