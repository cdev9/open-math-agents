import OMAStatements.S_mo_456293

/-!
# Seven steps in a four-dimensional random walk

The question builds a distance from a simple random walk. At every tick the walker chooses
one of eight neighbors with equal probability. G(x) counts the expected number of visits to x.
In four dimensions the proposed distance from the origin to a different site x is 1/√G(x).
If this were a distance, seven unit steps would always be enough to cover the direct distance
to their endpoint. We show a straight line of seven such steps already violates that rule.

Two rational functions sandwich G. The lower function vanishes off the ball of squared
radius 49. The upper function equals (121/500)/(s+2) outside it, where s is squared radius.
Inside the ball the table stores both functions in units of 10⁻¹⁰. It is indexed by a
permutation-invariant integer formed from the sums of second and fourth powers. The proof
checks every local inequality with exact arithmetic, including all boundary neighbors.
A series comparison and a finite maximum argument then prove the bounds on the infinite grid.
-/

open OMA.S_mo_456293
noncomputable section
namespace LatticePotential

/-! ## Counting walks and comparing their expected visits -/

abbrev Pos := Fin 4 → ℤ
abbrev Move := Fin 4 × Bool

def prob (k : ℕ) (x : Pos) : ℝ := (walks 4 k x : ℝ) / 8^k
def source (x : Pos) : ℝ := if x = 0 then 1 else 0
def mean (f : Pos → ℝ) (x : Pos) : ℝ := (∑ s : Move, f (x - step s)) / 8

private theorem walk_succ (k : ℕ) (x : Pos) :
    walks 4 (k+1) x = ∑ s : Move, walks 4 k (x-step s) := by
  classical
  simp only [walks, Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Move)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro f _
  simp [Fin.sum_univ_succ, Fin.consEquiv, eq_sub_iff_add_eq, add_comm]

private theorem prob_zero (x : Pos) : prob 0 x = source x := by
  classical
  by_cases h : x = 0 <;> simp [prob, walks, source, h, eq_comm]

private theorem prob_succ (k : ℕ) (x : Pos) : prob (k+1) x = mean (prob k) x := by
  simp only [prob,walk_succ, Nat.cast_sum, pow_succ, mean, Finset.sum_div]
  simp [div_div]

private theorem prob_pos (k : ℕ) (x : Pos) : 0 ≤ prob k x := by unfold prob; positivity

theorem mean_mono {f g : Pos → ℝ} (h : ∀ x, f x ≤ g x) (x : Pos) :
    mean f x ≤ mean g x := by
  unfold mean
  gcongr with s
  exact h _

private theorem part_succ (k : ℕ) (x : Pos) :
    (∑ j ∈ Finset.range (k+1), prob j x) =
      source x + mean (fun y => ∑ j ∈ Finset.range k, prob j y) x := by
  rw [Finset.sum_range_succ']
  simp only [prob_succ, prob_zero, mean, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

theorem green_bounds (U : Pos → ℝ) (hu : ∀ x, 0 ≤ U x)
    (hs : ∀ x, source x + mean U x ≤ U x) :
    (∀ x, G 4 x ≤ U x) ∧ (∀ x, G 4 x = source x + mean (G 4) x) := by
  have partial_le (k : ℕ) : ∀ x, ∑ j ∈ Finset.range k, prob j x ≤ U x := by
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      intro x
      rw [part_succ]
      exact (add_le_add_right (mean_mono ih x) _).trans (hs x)
  have sm (x : Pos) : Summable (fun k => prob k x) :=
    summable_of_sum_range_le (fun k => prob_pos k x) (fun k => partial_le k x)
  have gr (x : Pos) : G 4 x = ∑' k, prob k x := by norm_num [G,prob]
  constructor
  · intro x
    rw [gr]
    exact (sm x).tsum_le_of_sum_range_le (fun k => partial_le k x)
  · intro x
    rw [gr, (sm x).tsum_eq_zero_add]
    simp only [prob_zero,prob_succ,mean]
    congr 1
    simp_rw [div_eq_mul_inv]
    rw [tsum_mul_right, Summable.tsum_finsetSum (fun i _ => sm _)]
    simp_rw [← gr]

private theorem green_nonneg (x : Pos) : 0 ≤ G 4 x := by
  unfold G
  apply tsum_nonneg
  intro k
  positivity

theorem green_lower (L : Pos → ℝ) (B : Finset Pos)
    (outside : ∀ x, x ∉ B → L x ≤ 0)
    (subharm : ∀ x, 0 < L x → L x < source x + mean L x)
    (harm : ∀ x, G 4 x = source x + mean (G 4) x) (x : Pos) : L x ≤ G 4 x := by
  classical
  by_contra! h
  have hx : x ∈ B := by
    by_contra hn
    exact (outside x hn).not_gt (lt_of_le_of_lt (green_nonneg _) h)
  obtain ⟨z, hz, hzmax⟩ := B.exists_max_image (fun y => L y - G 4 y) ⟨x,hx⟩
  let M := L z - G 4 z
  have hm : 0 < M := lt_of_lt_of_le (sub_pos.mpr h) (hzmax x hx)
  have hbound (y : Pos) : L y ≤ G 4 y + M := by
    by_cases hy : y ∈ B
    · linarith [hzmax y hy]
    · linarith [outside y hy,green_nonneg y]
  have avgBd := mean_mono hbound z
  have av : mean (fun y => G 4 y + M) z = mean (G 4) z + M := by
    simp [mean, Finset.sum_add_distrib]
    ring
  rw [av] at avgBd
  have hL : 0 < L z := by dsimp [M] at hm; linarith [green_nonneg z]
  have hz' := subharm z hL
  dsimp [M] at avgBd
  linarith [harm z]

/-! ## Rational certificate for the interior -/

def coeff : ℕ → ℕ × ℕ
  | 0 => (12355701150, 12400515881)
  | 65 => (2355701250, 2400515781)
  | 130 => (978206437, 1023021399)
  | 195 => (579753903, 624570089)
  | 260 => (408304200, 453122410)
  | 1028 => (620671031, 665481171)
  | 1093 => (397617091, 442429238)
  | 1158 => (295601437, 340416966)
  | 1223 => (236854697, 281674530)
  | 2056 => (220930341, 265744609)
  | 2121 => (182897296, 227719093)
  | 2186 => (156523860, 201352904)
  | 3084 => (126093468, 170935372)
  | 3149 => (111755404, 156604307)
  | 4112 => (83626362, 128497412)
  | 5193 => (223965249, 268757359)
  | 5258 => (178723974, 223518060)
  | 5323 => (150320227, 195119115)
  | 5388 => (130158283, 174963420)
  | 6221 => (120310081, 165110613)
  | 6286 => (105952380, 150766112)
  | 6351 => (94588443, 139413286)
  | 7249 => (78848617, 123705428)
  | 7314 => (71584208, 116447387)
  | 8277 => (55497519, 100390318)
  | 10386 => (74466959, 119265388)
  | 10451 => (67451605, 112272720)
  | 10516 => (61453620, 106292062)
  | 11414 => (52114646, 97020792)
  | 11479 => (47847747, 92755963)
  | 12442 => (37627049, 82562754)
  | 15579 => (35124691, 80138646)
  | 15644 => (32363961, 77356632)
  | 16400 => (98707916, 143468546)
  | 16465 => (86619261, 131370008)
  | 16530 => (77291903, 122039970)
  | 16595 => (69686358, 114434829)
  | 16607 => (25404073, 70366396)
  | 17428 => (64550654, 109291596)
  | 17493 => (58615131, 103374556)
  | 17558 => (53499406, 98270103)
  | 18456 => (45393800, 90238668)
  | 18521 => (41700545, 86539746)
  | 19484 => (32720821, 77593904)
  | 20772 => (16326154, 61578078)
  | 21593 => (42654946, 87405098)
  | 21658 => (39110018, 83889218)
  | 21723 => (35927086, 80725878)
  | 22621 => (30474472, 75415692)
  | 22686 => (28027540, 72959946)
  | 23649 => (21759256, 66737941)
  | 26786 => (19975488, 65110909)
  | 26851 => (18280161, 63359776)
  | 27814 => (13887375, 58769132)
  | 31979 => (7248435, 52789559)
  | 32800 => (24525138, 69310217)
  | 32865 => (22496634, 67235743)
  | 32930 => (20595657, 65318045)
  | 33828 => (17117357, 61944979)
  | 33893 => (15472554, 60384802)
  | 34856 => (10776653, 56318650)
  | 37993 => (9700916, 55136686)
  | 38058 => (8451024, 53964257)
  | 39021 => (5875203, 50700477)
  | 40025 => (45983317, 90770163)
  | 40090 => (41804730, 86521179)
  | 40155 => (38174301, 82841062)
  | 40220 => (34959451, 79584192)
  | 41053 => (32361220, 76948026)
  | 41118 => (29624277, 74229876)
  | 41183 => (27162810, 71757427)
  | 42081 => (22722289, 67543126)
  | 42146 => (20852440, 65577113)
  | 43109 => (15890447, 60527052)
  | 45218 => (21257542, 65815909)
  | 45283 => (19333985, 63957380)
  | 45348 => (17593689, 62227682)
  | 46246 => (14030187, 59200281)
  | 46311 => (12759302, 57758971)
  | 47274 => (9120491, 53969261)
  | 49200 => (3637743, 47920458)
  | 50411 => (7768917, 52923517)
  | 50476 => (7058137, 51792327)
  | 51439 => (4898212, 48759688)
  | 56425 => (10452741, 55363882)
  | 56490 => (9460012, 54107713)
  | 56555 => (8486753, 52925356)
  | 57453 => (6424027, 50792807)
  | 57518 => (5392729, 49805898)
  | 82980 => (18331040, 63564883)
  | 83045 => (16777634, 61716186)
  | 83110 => (15326393, 60017236)
  | 83175 => (13978715, 58442437)
  | 84008 => (12780529, 57035221)
  | 84073 => (11462471, 55659202)
  | 84138 => (10297298, 54362659)
  | 85036 => (7371507, 52091001)
  | 85101 => (6662813, 50973385)
  | 86064 => (4484761, 47982588)
  | 88173 => (7256292, 50979950)
  | 88238 => (6003266, 49959879)
  | 88303 => (4987090, 48979296)
  | _ => (0,0)

/-! ## Bounds and the eight-neighbor test -/

abbrev Quad := ℕ → ℕ → ℕ → ℕ → ℚ

def r2 (a b c d : ℕ) := a^2+b^2+c^2+d^2
def key (a b c d : ℕ) := r2 a b c d + 64*(a^4+b^4+c^4+d^4)
def tailV (a b c d : ℕ) : ℚ := (121/500) / ((r2 a b c d : ℕ) + 2 : ℚ)
def hi (a b c d : ℕ) : ℚ := if r2 a b c d < 49 then
    ((coeff (key a b c d)).2 : ℚ) / 10000000000 else tailV a b c d
def lo (a b c d : ℕ) : ℚ := if r2 a b c d < 49 then
    ((coeff (key a b c d)).1 : ℚ) / 10000000000 else 0

def back (a : ℕ) := if a = 0 then 1 else a-1

def sumN (F : Quad) (a b c d : ℕ) : ℚ :=
  F (a+1) b c d + F (back a) b c d +
  (F a (b+1) c d + F a (back b) c d) +
  (F a b (c+1) d + F a b (back c) d) +
  (F a b c (d+1) + F a b c (back d))

def origin (a b c d : ℕ) : ℚ := if a+b+c+d = 0 then 1 else 0

def checkedAt (a b c d : ℕ) : Prop :=
  8 * origin a b c d + sumN hi a b c d ≤ 8 * hi a b c d ∧
    (lo a b c d = 0 ∨ 8 * lo a b c d < 8 * origin a b c d + sumN lo a b c d)

instance (a b c d : ℕ) : Decidable (checkedAt a b c d) := by unfold checkedAt; infer_instance

/-! ## Exhaustive local verification -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem finite0 : ∀ b c d : Fin 8, checkedAt 0 b.val c.val d.val := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem finite1 : ∀ b c d : Fin 8, checkedAt 1 b.val c.val d.val := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem finite2 : ∀ b c d : Fin 8, checkedAt 2 b.val c.val d.val := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem finite3 : ∀ b c d : Fin 8, checkedAt 3 b.val c.val d.val := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem finite4 : ∀ b c d : Fin 8, checkedAt 4 b.val c.val d.val := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem finite5 : ∀ b c d : Fin 8, checkedAt 5 b.val c.val d.val := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem finite6 : ∀ b c d : Fin 8, checkedAt 6 b.val c.val d.val := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem finite7 : ∀ b c d : Fin 8, checkedAt 7 b.val c.val d.val := by decide +kernel
theorem finiteCheck (a b c d : Fin 8) : checkedAt a.val b.val c.val d.val := by
  fin_cases a
  · exact finite0 b c d
  · exact finite1 b c d
  · exact finite2 b c d
  · exact finite3 b c d
  · exact finite4 b c d
  · exact finite5 b c d
  · exact finite6 b c d
  · exact finite7 b c d

/-! ## Superharmonicity outside the finite table -/

private theorem pair_bound (v s : ℚ) (h : v^2 ≤ s) :
    1/(s+3+2*v) + 1/(s+3-2*v) ≤
    2/(s+3) + 8*v^2/((s+3)*((s+3)^2-4*s)) := by
  have hs : 0 ≤ s := (sq_nonneg _).trans h
  have hp : 0 < s+3+2*v := by nlinarith [sq_nonneg (v+1)]
  have hm : 0 < s+3-2*v := by nlinarith [sq_nonneg (v-1)]
  have hu : 0 < s+3 := by linarith
  have hd : 0 < (s+3)^2-4*s := by nlinarith [sq_nonneg s]
  have he : 0 < (s+3)^2-4*v^2 := by linarith
  calc
    _ = 2/(s+3) + 8*v^2/((s+3)*((s+3)^2-4*v^2)) := by
      rw [← show (s+3+2*v)*(s+3-2*v) = (s+3)^2-4*v^2 by ring]
      field_simp
      ring
    _ ≤ _ := by
      gcongr

private theorem four_bound (a b c d : ℚ) (s : ℚ) (hs : s = a^2+b^2+c^2+d^2) :
    (1/(s+3+2*a) + 1/(s+3-2*a)) + (1/(s+3+2*b) + 1/(s+3-2*b)) +
    (1/(s+3+2*c) + 1/(s+3-2*c)) + (1/(s+3+2*d) + 1/(s+3-2*d)) ≤ 8/(s+2) := by
  have h (x : ℚ) (hx : x^2 ≤ s) := pair_bound x s hx
  have ha := h a (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d])
  have hb := h b (by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d])
  have hc := h c (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d])
  have hd := h d (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hu : 0 < s+3 := by linarith
  have hv : 0 < s+2 := by linarith
  have hw : 0 < (s+3)^2-4*s := by nlinarith [sq_nonneg s]
  calc
    _ ≤ 8/(s+3) + 8*s/((s+3)*((s+3)^2-4*s)) := by
      linear_combination (norm := ring_nf) ha + hb + hc + hd + (8 / ((s+3)*((s+3)^2-4*s))) * hs.symm.le <;> simp
    _ ≤ _ := by
      let D := (s+3)^2-4*s
      change 8/(s+3)+8*s/((s+3)*D) ≤ 8/(s+2)
      have hD : 0 < D := hw
      rw [show 8/(s+3)+8*s/((s+3)*D) = (8*D+8*s)/((s+3)*D) by field_simp]
      apply (div_le_div_iff₀ (mul_pos hu hD) hv).mpr
      dsimp [D]
      nlinarith

private theorem back_sq (a : ℕ) : (back a : ℚ)^2 = ((a:ℚ)-1)^2 := by
  cases a <;> simp [back]

private theorem step_sq (a : ℕ) : ((a+1 : ℕ):ℚ)^2 = (a:ℚ)^2 + 2*a+1 := by push_cast; ring

theorem tail_local (a b c d : ℕ) : sumN tailV a b c d ≤ 8*tailV a b c d := by
  let s : ℚ := a^2+b^2+c^2+d^2
  have hf := four_bound a b c d s rfl
  have hc := mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℚ) ≤ 121/500)
  unfold sumN tailV r2
  push_cast
  simp only [back_sq]
  dsimp [s] at hc
  exact le_trans (le_of_eq (by ring_nf)) (hc.trans (le_of_eq (by ring_nf)))

/-! ## The local test at every absolute-coordinate quadruple -/

private theorem far2 {a b c d : ℕ} (h : 7 ≤ a ∨ 7 ≤ b ∨ 7 ≤ c ∨ 7 ≤ d) : 49 ≤ r2 a b c d := by
  unfold r2
  rcases h with ha | hb | hc | hd
  · have h' := Nat.pow_le_pow_left ha 2
    omega
  · have h' := Nat.pow_le_pow_left hb 2
    omega
  · have h' := Nat.pow_le_pow_left hc 2
    omega
  · have h' := Nat.pow_le_pow_left hd 2
    omega

private theorem hi_far (a b c d : ℕ) (h : 7 ≤ a ∨ 7 ≤ b ∨ 7 ≤ c ∨ 7 ≤ d) :
    hi a b c d = tailV a b c d := if_neg (not_lt.mpr (far2 h))
theorem lo_far (a b c d : ℕ) (h : 7 ≤ a ∨ 7 ≤ b ∨ 7 ≤ c ∨ 7 ≤ d) :
    lo a b c d = 0 := if_neg (not_lt.mpr (far2 h))

theorem checked_all (a b c d : ℕ) : checkedAt a b c d := by
  by_cases h : a < 8 ∧ b < 8 ∧ c < 8 ∧ d < 8
  · exact finiteCheck ⟨a,h.1⟩ ⟨b,h.2.1⟩ ⟨c,h.2.2.1⟩ ⟨d,h.2.2.2⟩
  have hb (n : ℕ) : n ≤ back n + 1 := by unfold back; split <;> omega
  have ha' := hb a
  have hb' := hb b
  have hc' := hb c
  have hd' := hb d
  have hn : a+b+c+d ≠ 0 := by omega
  constructor
  · simp (disch := omega) only [origin, if_neg hn, mul_zero, zero_add, sumN, hi_far]
    exact tail_local a b c d
  · exact Or.inl (lo_far a b c d (by omega))

theorem hi_nonneg (a b c d : ℕ) : 0 ≤ hi a b c d := by
  unfold hi tailV
  split <;> positivity

/-! ## Pass from absolute coordinates to signed lattice points -/

def liftQ (F : Quad) (x : Pos) : ℝ :=
  (F (x 0).natAbs (x 1).natAbs (x 2).natAbs (x 3).natAbs : ℚ)

private theorem abs_pair (f : ℕ → ℝ) (z : ℤ) :
    f (z+1).natAbs + f (z-1).natAbs = f (z.natAbs+1) + f (back z.natAbs) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      change f (k+2) + f ((k:ℤ)+1-1).natAbs = f (k+2) + f (back (k+1))
      simp [back]
  | negSucc n => cases n <;> simp [back, Int.reduceNeg]; all_goals try ac_rfl

theorem mean_lift (F : Quad) (x : Pos) : mean (liftQ F) x =
    ((sumN F (x 0).natAbs (x 1).natAbs (x 2).natAbs (x 3).natAbs : ℚ) : ℝ)/8 := by
  unfold mean sumN
  congr 1
  simp [liftQ, Fintype.sum_prod_type, Fin.sum_univ_succ, step, Pi.single_apply]
  linear_combination
    abs_pair (fun n => (F n (x 1).natAbs (x 2).natAbs (x 3).natAbs : ℝ)) (x 0) +
    abs_pair (fun n => (F (x 0).natAbs n (x 2).natAbs (x 3).natAbs : ℝ)) (x 1) +
    abs_pair (fun n => (F (x 0).natAbs (x 1).natAbs n (x 3).natAbs : ℝ)) (x 2) +
    abs_pair (fun n => (F (x 0).natAbs (x 1).natAbs (x 2).natAbs n : ℝ)) (x 3)

theorem source_lift (x : Pos) : source x =
    ((origin (x 0).natAbs (x 1).natAbs (x 2).natAbs (x 3).natAbs : ℚ) : ℝ) := by
  have eq0 : x = 0 ↔ (x 0).natAbs + (x 1).natAbs + (x 2).natAbs + (x 3).natAbs = 0 := by
    constructor
    · rintro rfl; simp
    · intro h
      simp only [Nat.add_eq_zero_iff, Int.natAbs_eq_zero] at h
      funext i
      fin_cases i <;> simp [h.1.1.1, h.1.1.2, h.1.2, h.2]
  unfold source origin
  by_cases h : x = 0
  · rw [if_pos h, if_pos (eq0.mp h)]; norm_num
  · rw [if_neg h, if_neg (eq0.not.mp h)]; norm_num

/-! ## Sandwich the Green function -/

private theorem upper_lift (x : Pos) : source x + mean (liftQ hi) x ≤ liftQ hi x := by
  rw [source_lift, mean_lift]
  unfold liftQ
  have h := (checked_all (x 0).natAbs (x 1).natAbs (x 2).natAbs (x 3).natAbs).1
  have h' : origin (x 0).natAbs (x 1).natAbs (x 2).natAbs (x 3).natAbs +
      sumN hi (x 0).natAbs (x 1).natAbs (x 2).natAbs (x 3).natAbs / 8 ≤
      hi (x 0).natAbs (x 1).natAbs (x 2).natAbs (x 3).natAbs := by linarith
  exact_mod_cast h'


private theorem lower_lift (x : Pos) (hx : 0 < liftQ lo x) :
    liftQ lo x < source x + mean (liftQ lo) x := by
  rw [source_lift, mean_lift]
  unfold liftQ at *
  have h := (checked_all (x 0).natAbs (x 1).natAbs (x 2).natAbs (x 3).natAbs).2
  rcases h with h | h
  · rw [h] at hx; norm_num at hx
  · exact_mod_cast (show lo _ _ _ _ < origin _ _ _ _ + sumN lo _ _ _ _ / 8 by linarith)

theorem bounds (x : Pos) : liftQ lo x ≤ G 4 x ∧ G 4 x ≤ liftQ hi x := by
  let B : Finset Pos := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-7 : ℤ) 7)
  have outside (z : Pos) (hz : z ∉ B) : liftQ lo z ≤ 0 := by
    have hf : 7 ≤ (z 0).natAbs ∨ 7 ≤ (z 1).natAbs ∨ 7 ≤ (z 2).natAbs ∨ 7 ≤ (z 3).natAbs := by
      by_contra! h
      apply hz
      change z ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-7 : ℤ) 7)
      refine (Fintype.mem_piFinset (t := fun _ : Fin 4 => Finset.Icc (-7 : ℤ) 7) (f := z)).mpr ?_
      intro i
      have hi : (z i).natAbs < 7 := by
        fin_cases i
        · exact h.1
        · exact h.2.1
        · exact h.2.2.1
        · exact h.2.2.2
      simp only [Finset.mem_Icc]
      omega
    simp [liftQ, lo_far _ _ _ _ hf]
  have hu (z : Pos) : 0 ≤ liftQ hi z := by unfold liftQ; exact_mod_cast hi_nonneg _ _ _ _
  obtain ⟨hupper, hharm⟩ := green_bounds (liftQ hi) hu upper_lift
  exact ⟨green_lower (liftQ lo) B outside lower_lift hharm x, hupper x⟩

/-! ## Seven successive unit steps -/

def axis (k : ℕ) : Pos := fun i => if i=0 then (k:ℤ) else 0

private theorem axis_zero : axis 0 = 0 := by ext i; simp [axis]

private theorem axis_step (k : ℕ) : axis (k+1) - axis k = axis 1 := by
  funext i
  by_cases hi : i=0 <;> simp [axis,hi]

private theorem axis_dist (k : ℕ) : d 4 (axis (k+1)) (axis k) = d 4 (axis 1) 0 := by
  have hn : axis (k+1) ≠ axis k := by
    intro he
    have := congrFun he 0
    simp [axis] at this
  have h1 : axis 1 ≠ 0 := by intro he; have := congrFun he 0; simp [axis] at this
  rw [d, if_neg hn, axis_step, d, if_neg h1, sub_zero]

private theorem axis_d (k : ℕ) (hk : k ≠ 0) :
    d 4 (axis k) 0 = (Real.sqrt (G 4 (axis k)))⁻¹ := by
  have hn : axis k ≠ 0 := by
    intro he; have := congrFun he 0; simp [axis,hk] at this
  have hG : 0 ≤ G 4 (axis k) := by unfold G; apply tsum_nonneg; intro n; positivity
  rw [d, if_neg hn, sub_zero]
  norm_num only [Nat.cast_ofNat]
  rw [Real.rpow_neg hG, ← Real.sqrt_eq_rpow]

theorem violates (hb : 49*G 4 (axis 7) < G 4 (axis 1)) :
    ¬ (type_of% @OMA.S_mo_456293.main) := by
  intro hc
  obtain ⟨_, hpos, htri⟩ := hc 4 (by decide)
  have hn (k : ℕ) (hk : k≠0) : 0 < Real.sqrt (G 4 (axis k)) := by
    have he : axis k ≠ 0 := by intro h; have := congrFun h 0; simp [axis,hk] at this
    have h := hpos _ _ he
    rwa [axis_d k hk, inv_pos] at h
  have chain (k : ℕ) : d 4 (axis k) 0 ≤ (k:ℝ)*d 4 (axis 1) 0 := by
    induction k with
    | zero => simp [axis_zero,d]
    | succ k ih =>
      have h := htri (axis (k+1)) (axis k) 0
      rw [axis_dist] at h
      push_cast
      linarith
  have h := chain 7
  rw [axis_d 7 (by decide), axis_d 1 (by decide)] at h
  norm_num only [Nat.cast_ofNat] at h
  have h1 := hn 1 (by decide)
  have h7 := hn 7 (by decide)
  have ht : Real.sqrt (G 4 (axis 1)) ≤ 7 * Real.sqrt (G 4 (axis 7)) := by
    simpa [one_div, mul_comm] using (div_le_div_iff₀ h7 h1).mp (show 1 / Real.sqrt (G 4 (axis 7)) ≤ 7 / Real.sqrt (G 4 (axis 1)) by simpa [div_eq_mul_inv] using h)
  have hsq := mul_self_le_mul_self (le_of_lt h1) ht
  have gpos (k : ℕ) : 0 ≤ G 4 (axis k) := by unfold G; apply tsum_nonneg; intro n; positivity
  nlinarith only [hsq, hb, Real.sq_sqrt (gpos 1), Real.sq_sqrt (gpos 7)]

end LatticePotential

open LatticePotential

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456293.main) := by
  apply violates
  have low := (bounds (axis 1)).1
  have up := (bounds (axis 7)).2
  have lowVal : liftQ lo (axis 1) = (1884561/8000000:ℝ) := by
    change (lo 1 0 0 0 : ℝ) = _
    rw [show lo 1 0 0 0 = (1884561/8000000 : ℚ) by decide +kernel]
    norm_num
  have upVal : liftQ hi (axis 7) = (121/25500:ℝ) := by
    change (hi 7 0 0 0 : ℝ) = _
    rw [show hi 7 0 0 0 = (121/25500 : ℚ) by decide +kernel]
    norm_num
  rw [lowVal] at low
  rw [upVal] at up
  linarith
