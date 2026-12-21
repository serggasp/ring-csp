module

public import RingCSP.Zamir.ZTimeTop
public import RingCSP.Zamir.ZIsPolyT
public import RingCSP.Zamir.ZAnswer
public import RingCSP.WFree.BridgeW
public import RingCSP.Unif.UKC1
public import RingCSP.Unif.UPTabPolyT

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC RingCSP.Unif RingCSP.WFree

/-- **The last row of `tab:further`**, with time and space. -/
theorem zamirRowSpaceLogW : ZamirRowSpaceLogW := by
  obtain ⟨c1, hc1⟩ := exists_C1OK
  obtain ⟨cp, htab⟩ := polyT_tab c1
  obtain ⟨x0, hx0, n0, c₀, hc₀, c, e, hrun⟩ := zTop_bound c1 hc1 cp
  obtain ⟨hP⟩ := zTop_isPolyT c1 cp x0 n0 hx0 htab
  obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c', e'', hinj, hTM⟩ :=
    io_bridge_space2 (zTop c1 cp x0 n0) c₀ hc₀ c e
  refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c', e'', hinj, ?_⟩
  intro I hwf
  obtain ⟨T, S, hr, hT, hS⟩ := hrun I hwf
  have hx : (encNats I.nats).length ≤ I.m + (encNats I.nats).length := by omega
  have hPs : I.m + (encNats I.nats).length ≤ I.m + I.W + (encNats I.nats).length := by omega
  exact ⟨zAns (ofLEC I) n0, zAns_correct I hwf n0,
    hTM (encNats I.nats) (optWord (zAns (ofLEC I) n0)) (zRate I.m)
      (I.m + I.W + (encNats I.nats).length) (I.m + (encNats I.nats).length) T S
      (zRate_nonneg I.m) hx hPs hr hT hS⟩

end RingCSP.Zamir
