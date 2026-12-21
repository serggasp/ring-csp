module

public import RingCSP.SpecSpace4
public import RingCSP.Space2.ToO

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSP.Space2

theorem impliesGenfunBit : CorGenfunBitSpace → CorGenfunBit := by
  rintro ⟨c, hc, A, out, hA⟩
  refine ⟨c, hc, fun S s W => toOBody (A S s W),
    fun S s W e => toOLoc (A S s W) (out S s W e), ?_⟩
  intro S hS s W hs hW f hf
  obtain ⟨h1, h2, -⟩ := hA S hS s W hs hW f hf
  dsimp only
  simp only [RingCSP.Prog.toProg_eval, RingCSP.Prog.toProg_time, toOBody_getD, cost_toOBody]
  exact ⟨h1, h2⟩

theorem impliesLinearSparseBit : CorLinearSparseBitSpace → RingCSPSpecCosts.CorLinearSparseBit := by
  intro h c₀ hc₀
  obtain ⟨c, hc, Nb, A, out, hA⟩ := h c₀ hc₀
  refine ⟨c, hc, Nb, fun n s W F => toOBody (A n s W F),
    fun n s W F v => toOLoc (A n s W F) (out n s W F v), ?_⟩
  intro n s W hs hW F a h1 h2 h3 h4
  obtain ⟨g1, g2, -⟩ := hA n s W hs hW F a h1 h2 h3 h4
  dsimp only
  simp only [RingCSP.Prog.toProg_eval, RingCSP.Prog.toProg_time, toOBody_getD, cost_toOBody]
  exact ⟨g1, g2⟩

end RingCSP.Space4
