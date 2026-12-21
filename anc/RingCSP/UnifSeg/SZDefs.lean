module

public import RingCSP.UnifSeg.SNodeMean

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

/-- The work below `n` (fuel: the explicit height of `n`). -/
def uwzS (c1 cp : ℕ) (n : SNode) : ℕ := (uTreeS c1 cp).uwork ((uTreeS c1 cp).height n) n

/-- The tree analogue of `AchievableS (Khat x0 j) e D` for the segment tree. -/
def ZAchS (c1 cp x0 j : ℕ) (e D : ℝ) : Prop :=
  ∀ lam : ℕ, 1 ≤ lam → ∀ (fr : SFrame) (ctx : SCtx) (pad : List Unit), fr.K = Khat x0 j →
    (∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b ∧ fr.d a b ≤ 2 ^ lam) → PadOK cp x0 j pad →
    ∀ t : ℕ, (∀ A z, A < fr.K → uwzS c1 cp (SNode.oracleNode (fr :: ctx) A z) ≤ t) →
      uwzS c1 cp (.znf (ksS x0 j).tail pad (fr :: ctx)) ≤ costS (Khat x0 j) e D lam t

end RingCSP.UnifSeg
