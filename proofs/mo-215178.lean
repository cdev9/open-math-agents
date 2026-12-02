import OMAStatements.S_mo_215178
import Mathlib

namespace OMA.Aux215178

open OMA.S_mo_215178

noncomputable def pt (k : ℕ) : Simplex :=
  ⟨(1 / 2 : ℝ) ^ k, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

noncomputable def zeroPt : Simplex := ⟨0, le_refl 0, zero_le_one⟩

lemma rel_pt (k : ℕ) : RelationOnSimplex (pt k) (pt (k + 1)) := by
  unfold RelationOnSimplex half
  apply Subtype.ext
  simp only [pt]
  rw [pow_succ]
  ring

lemma mk_pt (k : ℕ) :
    (Quot.mk RelationOnSimplex (pt k) : Coequalizer) = Quot.mk RelationOnSimplex (pt 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    exact (Quot.sound (rel_pt k)).symm

def invt : Coequalizer → Prop :=
  Quot.lift (fun x : Simplex => (x : ℝ) = 0) (by
    intro a b h
    unfold RelationOnSimplex half at h
    have hb : (b : ℝ) = (a : ℝ) / 2 := by rw [← h]
    apply propext
    rw [hb]
    constructor
    · intro h0
      rw [h0]
      norm_num
    · intro h0
      linarith)

end OMA.Aux215178

open OMA.S_mo_215178 OMA.Aux215178 in
theorem OMA.solution : type_of% @OMA.S_mo_215178.main := by
  intro hT1
  have hcl : IsClosed ((Quot.mk RelationOnSimplex) ⁻¹'
      ({Quot.mk RelationOnSimplex (pt 0)} : Set Coequalizer)) :=
    IsClosed.preimage continuous_quot_mk isClosed_singleton
  have htend : Filter.Tendsto pt Filter.atTop (nhds zeroPt) := by
    rw [tendsto_subtype_rng]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmem := hcl.mem_of_tendsto htend (Filter.Eventually.of_forall (fun k => mk_pt k))
  have hmem' : (Quot.mk RelationOnSimplex zeroPt : Coequalizer)
      = Quot.mk RelationOnSimplex (pt 0) := hmem
  have h := congrArg invt hmem'
  simp [invt, zeroPt, pt] at h
