module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.Space2.ImpliesA

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

theorem TImplies_main : ImpliesPackingSpace := by
  intro h
  obtain ⟨hp, hc⟩ := h
  refine ⟨?_, ?_⟩
  · intro d hd
    obtain ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj, hw⟩ := hp d hd
    refine ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj, fun I hI' hP => ?_⟩
    obtain ⟨w, hw', hO⟩ := hw I hI' hP
    exact ⟨w, hw', hO.1⟩
  · intro d hd
    obtain ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj, hw⟩ := hc d hd
    refine ⟨c₀, hc₀, Γ, hI, hF, hD, hN, M, enc, c, e, hinj, fun I hI' hP => ?_⟩
    obtain ⟨w, hw', hO⟩ := hw I hI' hP
    exact ⟨w, hw', hO.1⟩

end RingCSP.Sparse2
