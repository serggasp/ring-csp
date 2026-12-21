module

public import RingCSP.Costs.CostDefs
public import RingCSP.Costs.ParseP
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

theorem wtNats_kronWT (s β : ℕ) (I : PInst) : wtNats (kronWT s β (toPT I)) = (kronI s β I).nats := by
  unfold wtNats kronWT toPT kronI WInst.nats PInst.deg
  simp [List.map_map, Function.comp_def, List.length_map]

theorem preC_eq (s : ℕ) (I : PInst) (hI : I.WellFormed s) :
    preC s (encNats I.nats) = encNats (kronI s (kβ s (encNats I.nats)) I).nats := by
  unfold preC
  rw [RingCSP.Group3.decNats_encNats, parseP_nats s I hI, wtNats_kronWT]

end RingCSP.Costs
