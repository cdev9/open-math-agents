import OMAStatements.S_mo_235835
import Mathlib

namespace OMA.Aux235835

open OMA.S_mo_235835

variable {G : Type} [Group G]

lemma mem_iff_nilp (n : ℕ) (x : MonoidAlgebra ℚ G ⧸ augIdeal G ^ n) :
    x ∈ (augIdeal G).map (Ideal.Quotient.mk (augIdeal G ^ n)) ↔ IsNilpotent x := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hsub : Subsingleton (MonoidAlgebra ℚ G ⧸ augIdeal G ^ 0) := by
      rw [Ideal.Quotient.subsingleton_iff, Submodule.pow_zero, Ideal.one_eq_top]
    have hx : x = 0 := Subsingleton.elim _ _
    subst hx
    exact ⟨fun _ => IsNilpotent.zero, fun _ => zero_mem _⟩
  · constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
      refine ⟨n, ?_⟩
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hy n)
    · rintro ⟨k, hk⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      apply Ideal.mem_map_of_mem
      have hn0 : n ≠ 0 := by omega
      have hH : ∀ a ∈ augIdeal G ^ n,
          (MonoidAlgebra.lift ℚ ℚ G (1 : G →* ℚ) : MonoidAlgebra ℚ G →+* ℚ) a = 0 :=
        fun a ha => RingHom.mem_ker.mp (Ideal.pow_le_self hn0 ha)
      have h1 : (Ideal.Quotient.lift (augIdeal G ^ n)
          (MonoidAlgebra.lift ℚ ℚ G (1 : G →* ℚ) : MonoidAlgebra ℚ G →+* ℚ) hH)
          (Ideal.Quotient.mk (augIdeal G ^ n) y) ^ k = 0 := by
        rw [← map_pow, hk, map_zero]
      have h2 := IsNilpotent.eq_zero ⟨k, h1⟩
      rw [Ideal.Quotient.lift_mk] at h2
      exact RingHom.mem_ker.mpr h2

end OMA.Aux235835

theorem OMA.solution : type_of% @OMA.S_mo_235835.main := by
  intro G _ n f x
  rw [OMA.Aux235835.mem_iff_nilp, OMA.Aux235835.mem_iff_nilp]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply f.injective
    rw [map_pow, hk, map_zero]
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← map_pow, hk, map_zero]⟩
