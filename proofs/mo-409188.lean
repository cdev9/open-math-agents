import OMAStatements.S_mo_409188
import Mathlib

namespace OMA.Aux409188

open OMA.S_mo_409188

theorem rho_nonneg (g : H) : 0 ≤ rho g := by
  unfold rho
  positivity

theorem key (x y z X Y Z p q : ℝ) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hp4 : (p ^ 2) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 + 16 * z ^ 2)
    (hq4 : (q ^ 2) ^ 2 = (X ^ 2 + Y ^ 2) ^ 2 + 16 * Z ^ 2) :
    ((x + X) ^ 2 + (y + Y) ^ 2) ^ 2 + 16 * (z + Z + (x * Y - y * X) / 2) ^ 2
      ≤ ((p + q) ^ 2) ^ 2 := by
  have h1 : ‖(⟨x ^ 2 + y ^ 2, 4 * z⟩ : ℂ)‖ = p ^ 2 := by
    have hsq : ‖(⟨x ^ 2 + y ^ 2, 4 * z⟩ : ℂ)‖ ^ 2 = (p ^ 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hp4]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have h2 : ‖(⟨X ^ 2 + Y ^ 2, 4 * Z⟩ : ℂ)‖ = q ^ 2 := by
    have hsq : ‖(⟨X ^ 2 + Y ^ 2, 4 * Z⟩ : ℂ)‖ ^ 2 = (q ^ 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hq4]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hu : x ^ 2 + y ^ 2 ≤ p ^ 2 := by
    have hsq : (x ^ 2 + y ^ 2) ^ 2 ≤ (p ^ 2) ^ 2 := by
      rw [hp4]
      nlinarith [sq_nonneg z]
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 hsq
  have hU : X ^ 2 + Y ^ 2 ≤ q ^ 2 := by
    have hsq : (X ^ 2 + Y ^ 2) ^ 2 ≤ (q ^ 2) ^ 2 := by
      rw [hq4]
      nlinarith [sq_nonneg Z]
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 hsq
  have h3 : ‖(⟨2 * (x * X + y * Y), 2 * (x * Y - y * X)⟩ : ℂ)‖ ≤ 2 * p * q := by
    have hsq : ‖(⟨2 * (x * X + y * Y), 2 * (x * Y - y * X)⟩ : ℂ)‖ ^ 2 ≤ (2 * p * q) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hmul : (x ^ 2 + y ^ 2) * (X ^ 2 + Y ^ 2) ≤ p ^ 2 * q ^ 2 :=
        mul_le_mul hu hU (by positivity) (by positivity)
      nlinarith [hmul]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have h4 : ‖(⟨x ^ 2 + y ^ 2, 4 * z⟩ : ℂ) + ⟨X ^ 2 + Y ^ 2, 4 * Z⟩
      + ⟨2 * (x * X + y * Y), 2 * (x * Y - y * X)⟩‖ ≤ (p + q) ^ 2 := by
    calc ‖(⟨x ^ 2 + y ^ 2, 4 * z⟩ : ℂ) + ⟨X ^ 2 + Y ^ 2, 4 * Z⟩
          + ⟨2 * (x * X + y * Y), 2 * (x * Y - y * X)⟩‖
        ≤ ‖(⟨x ^ 2 + y ^ 2, 4 * z⟩ : ℂ)‖ + ‖(⟨X ^ 2 + Y ^ 2, 4 * Z⟩ : ℂ)‖
          + ‖(⟨2 * (x * X + y * Y), 2 * (x * Y - y * X)⟩ : ℂ)‖ := norm_add₃_le
      _ ≤ p ^ 2 + q ^ 2 + 2 * p * q := by
        rw [h1, h2]
        linarith
      _ = (p + q) ^ 2 := by ring
  have h5 : ‖(⟨x ^ 2 + y ^ 2, 4 * z⟩ : ℂ) + ⟨X ^ 2 + Y ^ 2, 4 * Z⟩
      + ⟨2 * (x * X + y * Y), 2 * (x * Y - y * X)⟩‖ ^ 2
      = ((x + X) ^ 2 + (y + Y) ^ 2) ^ 2 + 16 * (z + Z + (x * Y - y * X) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im]
    ring
  rw [← h5]
  exact pow_le_pow_left₀ (norm_nonneg _) h4 2

theorem gauge_mul (g h : H) :
    Real.sqrt (Real.sqrt (rho (hmul g h))) ≤
      Real.sqrt (Real.sqrt (rho g)) + Real.sqrt (Real.sqrt (rho h)) := by
  have hp0 : 0 ≤ Real.sqrt (Real.sqrt (rho g)) := Real.sqrt_nonneg _
  have hq0 : 0 ≤ Real.sqrt (Real.sqrt (rho h)) := Real.sqrt_nonneg _
  have hp4 : ((Real.sqrt (Real.sqrt (rho g))) ^ 2) ^ 2 = rho g := by
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (rho_nonneg g)]
  have hq4 : ((Real.sqrt (Real.sqrt (rho h))) ^ 2) ^ 2 = rho h := by
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (rho_nonneg h)]
  have hk : rho (hmul g h) ≤
      ((Real.sqrt (Real.sqrt (rho g)) + Real.sqrt (Real.sqrt (rho h))) ^ 2) ^ 2 :=
    key g.1 g.2.1 g.2.2 h.1 h.2.1 h.2.2 _ _ hp0 hq0 hp4 hq4
  exact Real.sqrt_le_iff.2 ⟨by positivity, Real.sqrt_le_iff.2 ⟨by positivity, hk⟩⟩

theorem zero_aux (a1 a2 a3 b1 b2 b3 : ℝ)
    (h : ((-a1 + b1) ^ 2 + (-a2 + b2) ^ 2) ^ 2
      + 16 * (-a3 + b3 + (-a1 * b2 - -a2 * b1) / 2) ^ 2 = 0) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have hu : ((-a1 + b1) ^ 2 + (-a2 + b2) ^ 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg ((-a1 + b1) ^ 2 + (-a2 + b2) ^ 2),
      sq_nonneg (-a3 + b3 + (-a1 * b2 - -a2 * b1) / 2)]
  have hw : (-a3 + b3 + (-a1 * b2 - -a2 * b1) / 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg ((-a1 + b1) ^ 2 + (-a2 + b2) ^ 2),
      sq_nonneg (-a3 + b3 + (-a1 * b2 - -a2 * b1) / 2)]
  have hu' : (-a1 + b1) ^ 2 + (-a2 + b2) ^ 2 = 0 := (pow_eq_zero_iff two_ne_zero).1 hu
  have e1 : (-a1 + b1) ^ 2 = 0 := by nlinarith [sq_nonneg (-a1 + b1), sq_nonneg (-a2 + b2)]
  have e2 : (-a2 + b2) ^ 2 = 0 := by nlinarith [sq_nonneg (-a1 + b1), sq_nonneg (-a2 + b2)]
  have e1' : -a1 + b1 = 0 := (pow_eq_zero_iff two_ne_zero).1 e1
  have e2' : -a2 + b2 = 0 := (pow_eq_zero_iff two_ne_zero).1 e2
  have hw' : -a3 + b3 + (-a1 * b2 - -a2 * b1) / 2 = 0 := (pow_eq_zero_iff two_ne_zero).1 hw
  have hb1 : b1 = a1 := by linarith
  have hb2 : b2 = a2 := by linarith
  subst hb1 hb2
  refine ⟨rfl, rfl, ?_⟩
  ring_nf at hw'
  linarith

theorem f_assoc : ∀ a b c : H, hmul (hmul a b) c = hmul a (hmul b c) := by
  intro a b c
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [hmul] <;> ring

theorem f_unit : ∀ a : H, hmul 0 a = a ∧ hmul a 0 = a := by
  intro a
  constructor <;>
    (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [hmul, Prod.fst_zero, Prod.snd_zero] <;> ring)

theorem f_inverse : ∀ a : H, hmul (hinv a) a = 0 ∧ hmul a (hinv a) = 0 := by
  intro a
  constructor <;>
    (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [hmul, hinv, Prod.fst_zero, Prod.snd_zero] <;> ring)

theorem f_mul_smooth : ContDiff ℝ ⊤ (fun p : H × H => hmul p.1 p.2) := by
  unfold hmul
  fun_prop

theorem f_inv_smooth : ContDiff ℝ ⊤ hinv := by
  unfold hinv
  fun_prop

theorem f_comm : ∀ a b c : H, let k := hmul (hmul (hmul a b) (hinv a)) (hinv b);
    hmul c k = hmul k c := by
  intro a b c
  show hmul c (hmul (hmul (hmul a b) (hinv a)) (hinv b))
    = hmul (hmul (hmul (hmul a b) (hinv a)) (hinv b)) c
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [hmul, hinv] <;> ring

theorem f_zero : ∀ a b : H, Kdist a b = 0 ↔ a = b := by
  intro a b
  unfold Kdist
  rw [Real.sqrt_eq_zero (Real.sqrt_nonneg _), Real.sqrt_eq_zero (rho_nonneg _)]
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := zero_aux a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 h
    exact Prod.ext h1 (Prod.ext h2 h3)
  · rintro rfl
    simp only [rho, hmul, hinv]
    ring

theorem f_symm : ∀ a b : H, Kdist a b = Kdist b a := by
  intro a b
  unfold Kdist
  congr 2
  simp only [rho, hmul, hinv]
  ring

theorem f_triangle : ∀ a b c : H, Kdist a c ≤ Kdist a b + Kdist b c := by
  intro a b c
  have h := gauge_mul (hmul (hinv a) b) (hmul (hinv b) c)
  have e : hmul (hmul (hinv a) b) (hmul (hinv b) c) = hmul (hinv a) c := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [hmul, hinv] <;> ring
  rw [e] at h
  exact h

theorem f_left : ∀ a b c : H, Kdist (hmul a b) (hmul a c) = Kdist b c := by
  intro a b c
  have e : hmul (hinv (hmul a b)) (hmul a c) = hmul (hinv b) c := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [hmul, hinv] <;> ring
  unfold Kdist
  rw [e]

theorem f_cont : Continuous (fun p : H × H => Kdist p.1 p.2) := by
  unfold Kdist rho hmul hinv
  fun_prop

theorem f_dil_smooth : ContDiff ℝ ⊤ (fun p : ℝ × H => dil p.1 p.2) := by
  unfold dil
  fun_prop

theorem f_dil_mul : ∀ (t : ℝ) (a b : H), dil t (hmul a b) = hmul (dil t a) (dil t b) := by
  intro t a b
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [hmul, dil] <;> ring

theorem f_dil_one : ∀ a : H, dil 1 a = a := by
  intro a
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [dil] <;> ring

theorem f_dil_comp : ∀ (s t : ℝ) (a : H), dil (s * t) a = dil s (dil t a) := by
  intro s t a
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [dil] <;> ring

theorem f_homothety : ∀ t : ℝ, 0 < t → ∀ a b : H, Kdist (dil t a) (dil t b) = t * Kdist a b := by
  intro t ht a b
  unfold Kdist
  have e : rho (hmul (hinv (dil t a)) (dil t b)) = (t ^ 2) ^ 2 * rho (hmul (hinv a) b) := by
    simp only [rho, hmul, hinv, dil]
    ring
  rw [e, Real.sqrt_mul' _ (rho_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_mul' _ (Real.sqrt_nonneg _), Real.sqrt_sq ht.le]

theorem w1 (s : ℝ) : rho (hmul (hinv 0) ((0 : ℝ), s, s ^ 2)) = 17 * s ^ 4 := by
  simp only [rho, hmul, hinv, Prod.fst_zero, Prod.snd_zero]
  ring

theorem w2 (s : ℝ) : rho (hmul (hinv 0) (2 * s, (0 : ℝ), 2 * s ^ 2)) = 80 * s ^ 4 := by
  simp only [rho, hmul, hinv, Prod.fst_zero, Prod.snd_zero]
  ring

theorem w3 (s : ℝ) :
    rho (hmul (hinv ((0 : ℝ), s, s ^ 2)) (2 * s, (0 : ℝ), 2 * s ^ 2)) = 89 * s ^ 4 := by
  simp only [rho, hmul, hinv]
  ring

theorem w4 (s : ℝ) :
    rho (hmul (hinv ((0 : ℝ), s, s ^ 2)) (dil (1 / 2) (2 * s, (0 : ℝ), 2 * s ^ 2))) = 4 * s ^ 4 := by
  simp only [rho, hmul, hinv, dil]
  ring

theorem w5 (s : ℝ) :
    rho (hmul (hinv 0) (dil (1 / 2) (2 * s, (0 : ℝ), 2 * s ^ 2))) = 5 * s ^ 4 := by
  simp only [rho, hmul, hinv, dil, Prod.fst_zero, Prod.snd_zero]
  ring

end OMA.Aux409188

open OMA.S_mo_409188 OMA.Aux409188 in
theorem OMA.solution : type_of% @OMA.S_mo_409188.main := by
  refine ⟨⟨f_assoc, f_unit, f_inverse, f_mul_smooth, f_inv_smooth, f_comm,
    fun a b => Real.sqrt_nonneg _, f_zero, f_symm, f_triangle, f_left, f_cont, f_dil_smooth,
    f_dil_mul, f_dil_one, f_dil_comp, f_homothety⟩, ?_⟩
  intro M hM
  have hs : (0 : ℝ) < M + 1 := by linarith
  have hs4 : (0 : ℝ) < (M + 1) ^ 4 := pow_pos hs 4
  refine ⟨((0 : ℝ), M + 1, (M + 1) ^ 2), (2 * (M + 1), (0 : ℝ), 2 * (M + 1) ^ 2), ?_, ?_, ?_⟩
  · unfold Kdist
    rw [w1]
    refine (Real.lt_sqrt hM.le).2 ((Real.lt_sqrt (by positivity)).2 ?_)
    have h4 := pow_pos hM 4
    have h3 := pow_pos hM 3
    have h2 := pow_pos hM 2
    nlinarith
  · unfold Kdist
    rw [w2, w3]
    refine Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) (Real.sqrt_lt_sqrt (by positivity) ?_)
    linarith
  · unfold Kdist
    rw [w4, w5]
    refine Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) (Real.sqrt_lt_sqrt (by positivity) ?_)
    linarith
