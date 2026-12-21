module

public import RingCSP.A3.A3Defs

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

theorem computesWithin_mono {A : Alg} {S : Shape} {T T' : ℝ} (h : ComputesWithin A S T)
    (hT : T ≤ T') : ComputesWithin A S T' :=
  ⟨le_trans h.1 hT, h.2⟩

end RingCSP.A3
