import OMAStatements.S_mo_227246
import Mathlib

namespace OMA.Aux227246

open OMA.S_mo_227246

theorem two_rows {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (r : ℕ) (hr : 0 < r) (hm : r + 3 ≤ m)
    (hD : DistinctFrom A r) (a b : Fin m) (hab : a < b) (hb : (b:ℕ) ≤ 2)
    (T : Finset (Fin m)) (hT : ∀ c ∈ T, A a c = A b c) (hcard : r ≤ T.card) : False := by
  have ha : (a:ℕ) ≤ 2 := by
    have h := Fin.lt_def.mp hab
    omega
  have hmono : ∀ (x0 : Fin m), (x0:ℕ) ≤ 2 →
      StrictMono (fun x : Fin r => if (x:ℕ) = 0 then x0 else (⟨(x:ℕ) + 2, by omega⟩ : Fin m)) := by
    intro x0 hx0 x y hxy
    have hxy' := Fin.lt_def.mp hxy
    show (if (x:ℕ) = 0 then x0 else (⟨(x:ℕ) + 2, by omega⟩ : Fin m))
      < (if (y:ℕ) = 0 then x0 else (⟨(y:ℕ) + 2, by omega⟩ : Fin m))
    split_ifs with h1 h2 h2
    · omega
    · rw [Fin.lt_def]
      show (x0:ℕ) < (y:ℕ) + 2
      omega
    · omega
    · rw [Fin.lt_def]
      show (x:ℕ) + 2 < (y:ℕ) + 2
      omega
  let i : Fin r ↪o Fin m := OrderEmbedding.ofStrictMono _ (hmono a ha)
  let i' : Fin r ↪o Fin m := OrderEmbedding.ofStrictMono _ (hmono b hb)
  let j : Fin r ↪o Fin m := (Fin.castLEOrderEmb hcard).trans (T.orderEmbOfFin rfl)
  have hj : ∀ y : Fin r, j y ∈ T := fun y => Finset.orderEmbOfFin_mem T rfl _
  have heq : A.submatrix i j = A.submatrix i' j := by
    ext x y
    show A (if (x:ℕ) = 0 then a else (⟨(x:ℕ) + 2, by omega⟩ : Fin m)) (j y)
      = A (if (x:ℕ) = 0 then b else (⟨(x:ℕ) + 2, by omega⟩ : Fin m)) (j y)
    split_ifs with h
    · exact hT _ (hj y)
    · rfl
  have hii := (hD r le_rfl i j i' j heq).1
  have h0 := congrArg (fun e : Fin r ↪o Fin m => e ⟨0, hr⟩) hii
  have h1 : a = b := h0
  exact absurd h1 (ne_of_lt hab)

theorem bound (m r : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (hr : 0 < r) (hB : Binary A)
    (hD : DistinctFrom A r) : m ≤ 3 * r + 3 := by
  by_contra hcon
  have hm : 3 * r + 4 ≤ m := by omega
  classical
  have key : ∀ a b : Fin m, a < b → (b:ℕ) ≤ 2 →
      (Finset.univ.filter (fun c => A a c = A b c)).card < r := by
    intro a b hab hb
    by_contra hge
    exact two_rows A r hr (by omega) hD a b hab hb _
      (fun c hc => (Finset.mem_filter.mp hc).2) (not_lt.mp hge)
  have h01 := key ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by norm_num)) (by show (1:ℕ) ≤ 2; omega)
  have h02 := key ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by norm_num)) (by show (2:ℕ) ≤ 2; omega)
  have h12 := key ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by norm_num)) (by show (2:ℕ) ≤ 2; omega)
  have hcover : (Finset.univ : Finset (Fin m)) ⊆
      (Finset.univ.filter (fun c => A ⟨0, by omega⟩ c = A ⟨1, by omega⟩ c)
        ∪ Finset.univ.filter (fun c => A ⟨0, by omega⟩ c = A ⟨2, by omega⟩ c))
        ∪ Finset.univ.filter (fun c => A ⟨1, by omega⟩ c = A ⟨2, by omega⟩ c) := by
    intro c _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hB ⟨0, by omega⟩ c with h0 | h0 <;> rcases hB ⟨1, by omega⟩ c with h1 | h1 <;>
      rcases hB ⟨2, by omega⟩ c with h2 | h2 <;> rw [h0, h1, h2] <;> norm_num
  have hcardle := Finset.card_le_card hcover
  have hu1 := Finset.card_union_le
    (Finset.univ.filter (fun c => A ⟨0, by omega⟩ c = A ⟨1, by omega⟩ c)
      ∪ Finset.univ.filter (fun c => A ⟨0, by omega⟩ c = A ⟨2, by omega⟩ c))
    (Finset.univ.filter (fun c => A ⟨1, by omega⟩ c = A ⟨2, by omega⟩ c))
  have hu2 := Finset.card_union_le
    (Finset.univ.filter (fun c => A ⟨0, by omega⟩ c = A ⟨1, by omega⟩ c))
    (Finset.univ.filter (fun c => A ⟨0, by omega⟩ c = A ⟨2, by omega⟩ c))
  rw [Finset.card_univ, Fintype.card_fin] at hcardle
  omega

end OMA.Aux227246

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_227246.main := by
  refine ⟨fun m r A hr hB hD => OMA.Aux227246.bound m r A hr hB hD, ?_⟩
  intro γ hγ0 hγ1
  have ht : Tendsto (fun x : ℝ => x ^ (-(1 - γ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hev1 : ∀ᶠ x : ℝ in atTop, x ^ (-(1 - γ)) < 1 / 6 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ x : ℝ in atTop, (13:ℝ) ≤ x := eventually_ge_atTop 13
  have hevR : ∀ᶠ x : ℝ in atTop, 3 * (x ^ γ + 1) + 3 < x := by
    filter_upwards [hev1, hev2] with x h1 h2
    have hx0 : (0:ℝ) < x := by linarith
    have hsplit : x ^ γ = x * x ^ (-(1 - γ)) := by
      have e : γ = 1 + (-(1 - γ)) := by ring
      conv_lhs => rw [e]
      rw [Real.rpow_add hx0, Real.rpow_one]
    have hlt : x ^ γ < x * (1 / 6) := by
      rw [hsplit]
      exact mul_lt_mul_of_pos_left h1 hx0
    linarith
  have hevN : ∀ᶠ n : ℕ in atTop, 3 * (((n:ℝ)) ^ γ + 1) + 3 < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually hevR
  filter_upwards [hevN, eventually_gt_atTop 0] with n hn hn0
  rintro ⟨m, A, hrank, hB, hD⟩
  have hceil_lt : (⌈(n:ℝ) ^ γ⌉₊ : ℝ) < (n:ℝ) ^ γ + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hpos : 0 < ⌈(n:ℝ) ^ γ⌉₊ := by
    apply Nat.ceil_pos.mpr
    have hn0' : (0:ℝ) < n := by exact_mod_cast hn0
    positivity
  have h1 := OMA.Aux227246.bound m _ A hpos hB hD
  have h2 : A.rank ≤ Fintype.card (Fin m) := A.rank_le_card_width
  rw [Fintype.card_fin, hrank] at h2
  have h3 : (n:ℝ) ≤ 3 * (⌈(n:ℝ) ^ γ⌉₊ : ℝ) + 3 := by
    have h4 : n ≤ 3 * ⌈(n:ℝ) ^ γ⌉₊ + 3 := le_trans h2 h1
    exact_mod_cast h4
  linarith
