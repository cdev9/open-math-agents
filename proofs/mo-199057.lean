import OMAStatements.S_mo_199057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199057.main := by
  intro A _ _ hfg hN hff
  rw [IsNoetherianRing, isNoetherian_iff'] at hN ⊢
  haveI := hN
  haveI := hff
  let e : Ideal A ↪o Ideal (AdicCompletion (IsLocalRing.maximalIdeal A) A) :=
    OrderEmbedding.ofMapLEIff
      (Ideal.map (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)))
      (fun I J => ⟨fun h => by
        have h1 := Ideal.comap_mono
          (f := algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)) h
        rwa [Ideal.comap_map_eq_self_of_faithfullyFlat,
          Ideal.comap_map_eq_self_of_faithfullyFlat] at h1,
        fun h => Ideal.map_mono h⟩)
  exact e.wellFoundedGT
