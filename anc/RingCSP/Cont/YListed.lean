module

public import RingCSP.Cont.YDecode
public import RingCSP.Cont.YContain

@[expose] public section

namespace RingCSP.Cont.Y

open Finset RingCSPSpecCont RingCSP.Cont

theorem yAnswer_listed (I : VDigraph) (hwf : I.WellFormed) (b : ℕ) :
    IsOptMax (yAnswer I .long b (yListed I.G)) I.IsCycle List.length ∧
      IsOptMin (yAnswer I .pc b (yListed I.G)) I.IsCycle I.pcCost ∧
      IsOptMax (yAnswer I .orient b (yListed I.G)) (fun c => I.IsCycle c ∧ I.cycWt c ≤ b)
        I.prize :=
  yAnswer_correct I hwf (yListed I.G) (fun c hc r hr => cycle_listed I hwf c hc r hr) b

end RingCSP.Cont.Y
