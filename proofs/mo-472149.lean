import OMAStatements.S_mo_472149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hM π
  have huniq : ∀ v a b, (M.map π.toEmbedding).Adj v a → (M.map π.toEmbedding).Adj v b → a = b := by
    intro v a b ha hb
    rw [SimpleGraph.map_adj] at ha hb
    obtain ⟨u, w, huw, rfl, rfl⟩ := ha
    obtain ⟨u', w', huw', hu', rfl⟩ := hb
    have hu : u' = u := π.toEmbedding.injective hu'
    subst hu
    obtain ⟨z, _, hz⟩ := hM u'
    rw [hz w huw, hz w' huw']
  intro v c hc
  have h1 := hc.snd_ne_penultimate
  have h2 := c.adj_snd hc.not_nil
  have h3 := c.adj_penultimate hc.not_nil
  exact h1 (huniq v _ _ h2 h3.symm)
