module

public import RingCSP.Chrom.BodyRuns
public import RingCSP.Chrom.LoopRuns
public import RingCSP.Chrom.MachinePolyT
public import RingCSP.Chrom.BodyMax
public import RingCSP.Chrom.SmallRate
public import RingCSP.Chrom.FinalArith
public import RingCSP.Chrom.Parse
public import RingCSP.Unif.UKC1
public import RingCSP.Unif.UPTabPolyT
public import RingCSP.Group3.Bridge

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

/-- **`cor:chromatic`** (time part). -/
theorem cor_chromatic : RingCSPSpecChrom.CorChromatic := by
  obtain ⟨c1, hc1⟩ := exists_C1OK
  obtain ⟨cp, htab⟩ := polyT_tab c1
  obtain ⟨x0, c, hc, e, hbody⟩ := body_runs c1 hc1 cp
  obtain ⟨hP⟩ := chM_isPolyT c1 cp x0 htab
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C, q, hinj, hTM⟩ :=
    RingCSP.Group3.stepped_singleTape (chM c1 cp x0)
  obtain ⟨k, hloop⟩ := chM_runs c1 cp x0 c e hbody
  obtain ⟨A, hA, hmax⟩ := bodyMax_le
  obtain ⟨c₀, hc₀, c', e', har⟩ := final_arith C q k e A c hA hc
  refine ⟨c₀, hc₀, Γ, i1, i2, i3, i4, TM, enc, c', e', hinj, fun G hG => ?_⟩
  obtain ⟨t, Sz, ht, hSz, hrun⟩ := hloop G hG
  have hM := hTM _ _ _ _ hrun
  refine Relation.RelatesWithinSteps.mono ?_ hM
  exact har (chInput G).length G.E.length t Sz (bodyMax c G.E.length) (chRate G.E.length)
    (chRate_nonneg _) (length_le_input G) (hmax c hc _) ht hSz

end RingCSP.Chrom
