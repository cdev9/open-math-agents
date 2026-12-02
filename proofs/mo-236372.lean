import OMAStatements.S_mo_236372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236372.main := by
  intro G _ _ a b k hk ha hb hgen
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at hk
  have hπs : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk_surjective
  have ha2 : (Abelianization.of a : Abelianization G) ^ 2 = 1 := by
    rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
  have hbk : (Abelianization.of b : Abelianization G) ^ (2 ^ k) = 1 := by
    rw [← map_pow, ← hb, pow_orderOf_eq_one, map_one]
  have hak : (Abelianization.of a : Abelianization G) ^ (2 ^ k) = 1 := by
    obtain ⟨m, hm⟩ := dvd_pow_self 2 hk0
    rw [hm, pow_mul, ha2, one_pow]
  have htop : Subgroup.closure
      ({Abelianization.of a, Abelianization.of b} : Set (Abelianization G)) = ⊤ := by
    have h := congrArg (Subgroup.map (Abelianization.of : G →* Abelianization G)) hgen
    rw [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top_of_surjective _ hπs] at h
    exact h
  have hexp : ∀ x : Abelianization G, x ^ (2 ^ k) = 1 := by
    intro x
    have hx : x ∈ Subgroup.closure
        ({Abelianization.of a, Abelianization.of b} : Set (Abelianization G)) := by
      rw [htop]
      trivial
    have hle : Subgroup.closure
        ({Abelianization.of a, Abelianization.of b} : Set (Abelianization G))
        ≤ (powMonoidHom (2 ^ k) : Abelianization G →* Abelianization G).ker := by
      rw [Subgroup.closure_le]
      rintro y (rfl | rfl)
      · exact MonoidHom.mem_ker.mpr hak
      · exact MonoidHom.mem_ker.mpr hbk
    exact MonoidHom.mem_ker.mp (hle hx)
  have hsup : Subgroup.zpowers (Abelianization.of a : Abelianization G)
      ⊔ Subgroup.zpowers (Abelianization.of b : Abelianization G) = ⊤ := by
    rw [Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure, ← Subgroup.closure_union,
      Set.singleton_union]
    exact htop
  have hΦ : Function.Surjective
      ((Subgroup.zpowers (Abelianization.of a : Abelianization G)).subtype.coprod
        (Subgroup.zpowers (Abelianization.of b : Abelianization G)).subtype) := by
    intro x
    have hx : x ∈ Subgroup.zpowers (Abelianization.of a : Abelianization G)
        ⊔ Subgroup.zpowers (Abelianization.of b : Abelianization G) := by
      rw [hsup]
      trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.mp hx
    exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), by simp⟩
  have hdvd := Subgroup.card_dvd_of_surjective _ hΦ
  rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers] at hdvd
  have h1 : orderOf (Abelianization.of a : Abelianization G) ∣ 2 := orderOf_dvd_of_pow_eq_one ha2
  have h2 : orderOf (Abelianization.of b : Abelianization G) ∣ 2 ^ k :=
    orderOf_dvd_of_pow_eq_one hbk
  refine ⟨hdvd.trans ?_, hexp⟩
  rw [pow_succ']
  exact mul_dvd_mul h1 h2
