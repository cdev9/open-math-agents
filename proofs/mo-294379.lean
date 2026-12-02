import OMAStatements.S_mo_294379
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294379.main) := by
  intro hmain
  let c : Set.Icc (0:ℝ) 1 → OMA.S_mo_294379.Space PUnit :=
    fun t => ⟨fun _ => t, upperSemicontinuous_const⟩
  let ev : OMA.S_mo_294379.Space PUnit → Set.Icc (0:ℝ) 1 := fun s => s.1 PUnit.unit
  have hc : Continuous c :=
    Continuous.subtype_mk (continuous_pi fun _ => continuous_id) _
  have hev : Continuous ev := (continuous_apply PUnit.unit).comp continuous_subtype_val
  have hcev : ∀ s, c (ev s) = s := by
    intro s
    apply Subtype.ext
    funext u
    rfl
  have zero_mem : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have one_mem : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have half_mem : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h, hh⟩ := hmain PUnit (c ⟨0, zero_mem⟩) (c ⟨1/2, half_mem⟩)
  let G : ℝ → ℝ :=
    fun t => ((ev (h (c (Set.projIcc (0:ℝ) 1 zero_le_one t))) : Set.Icc (0:ℝ) 1) : ℝ)
  have hG : Continuous G :=
    continuous_subtype_val.comp (hev.comp (h.continuous.comp (hc.comp continuous_projIcc)))
  have hGmem : ∀ x : Set.Icc (0:ℝ) 1,
      G (x : ℝ) = ((ev (h (c x)) : Set.Icc (0:ℝ) 1) : ℝ) := by
    intro x
    show ((ev (h (c (Set.projIcc (0:ℝ) 1 zero_le_one (x:ℝ)))) : Set.Icc (0:ℝ) 1) : ℝ) = _
    rw [Set.projIcc_val]
  have hGinj : ∀ x y : Set.Icc (0:ℝ) 1, G (x:ℝ) = G (y:ℝ) → x = y := by
    intro x y hxy
    rw [hGmem, hGmem] at hxy
    have h1 : ev (h (c x)) = ev (h (c y)) := Subtype.ext hxy
    have h2 : h (c x) = h (c y) := by
      rw [← hcev (h (c x)), ← hcev (h (c y)), h1]
    have h3 : c x = c y := h.injective h2
    have h4 : ev (c x) = ev (c y) := congrArg ev h3
    exact h4
  have hG0 : G 0 = 1/2 := by
    have h0 := hGmem ⟨0, zero_mem⟩
    have h0' : G 0 = ((ev (h (c ⟨0, zero_mem⟩)) : Set.Icc (0:ℝ) 1) : ℝ) := h0
    rw [h0', hh]
  have hG1 : G ((ev (h.symm (c ⟨0, zero_mem⟩)) : Set.Icc (0:ℝ) 1) : ℝ) = 0 := by
    rw [hGmem, hcev, h.apply_symm_apply]
  have hG2 : G ((ev (h.symm (c ⟨1, one_mem⟩)) : Set.Icc (0:ℝ) 1) : ℝ) = 1 := by
    rw [hGmem, hcev, h.apply_symm_apply]
  have hx1pos : (0:ℝ) < ((ev (h.symm (c ⟨0, zero_mem⟩)) : Set.Icc (0:ℝ) 1) : ℝ) := by
    rcases eq_or_lt_of_le (ev (h.symm (c ⟨0, zero_mem⟩))).2.1 with h0 | h0
    · exfalso
      rw [← h0, hG0] at hG1
      norm_num at hG1
    · exact h0
  have hx2pos : (0:ℝ) < ((ev (h.symm (c ⟨1, one_mem⟩)) : Set.Icc (0:ℝ) 1) : ℝ) := by
    rcases eq_or_lt_of_le (ev (h.symm (c ⟨1, one_mem⟩))).2.1 with h0 | h0
    · exfalso
      rw [← h0, hG0] at hG2
      norm_num at hG2
    · exact h0
  have hivt := intermediate_value_uIcc
    (a := ((ev (h.symm (c ⟨0, zero_mem⟩)) : Set.Icc (0:ℝ) 1) : ℝ))
    (b := ((ev (h.symm (c ⟨1, one_mem⟩)) : Set.Icc (0:ℝ) 1) : ℝ)) hG.continuousOn
  have hmem : (1/2:ℝ) ∈ Set.uIcc
      (G ((ev (h.symm (c ⟨0, zero_mem⟩)) : Set.Icc (0:ℝ) 1) : ℝ))
      (G ((ev (h.symm (c ⟨1, one_mem⟩)) : Set.Icc (0:ℝ) 1) : ℝ)) := by
    rw [hG1, hG2, Set.uIcc_of_le zero_le_one]
    exact half_mem
  obtain ⟨t, ht, hGt⟩ := hivt hmem
  have htpos : 0 < t := lt_of_lt_of_le (lt_min hx1pos hx2pos) ht.1
  have htle : t ≤ 1 := le_trans ht.2
    (max_le (ev (h.symm (c ⟨0, zero_mem⟩))).2.2 (ev (h.symm (c ⟨1, one_mem⟩))).2.2)
  have key := hGinj ⟨t, htpos.le, htle⟩ ⟨0, zero_mem⟩ (by
    show G t = G 0
    rw [hGt, hG0])
  have ht0 : t = 0 := congrArg Subtype.val key
  linarith
