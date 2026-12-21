module

public import RingCSP.Unif.UNodeMean
public import RingCSP.Rcsp.SqrtDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Alg

/-- The work below `n` (fuel: the explicit height of `n`). -/
def uwz (c1 : ℕ) (n : UNode) : ℕ := (uTree c1).uwork ((uTree c1).height n) n

/-- The tree analogue of `AchievableS (Khat x0 j) e D` (see the header). -/
def ZAch (c1 x0 j : ℕ) (e D : ℝ) : Prop :=
  ∀ lam : ℕ, 1 ≤ lam → ∀ (fr : UFrame) (ctx : UCtx), fr.K = Khat x0 j →
    (∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b ∧ fr.d a b ≤ 2 ^ lam) →
    ∀ t : ℕ, (∀ A z, A < fr.K → uwz c1 (UNode.oracleNode (fr :: ctx) A z) ≤ t) →
      uwz c1 (.znf (ksU x0 j).tail (fr :: ctx)) ≤ costS (Khat x0 j) e D lam t

end RingCSP.Unif
