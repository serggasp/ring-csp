module

public import RingCSP.Value.Runs
public import RingCSP.Value.MachinePolyT
public import RingCSP.Value.Rate
public import RingCSP.Value.FinalArith
public import RingCSP.Unif.UKC1
public import RingCSP.Unif.UPTabPolyT
public import RingCSP.Group3.Bridge

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

/-- **`cor:value`.** -/
theorem cor_value : RingCSPSpecValue.CorValue := by
  obtain ⟨c1, hc1⟩ := exists_C1OK
  obtain ⟨cp, htab⟩ := polyT_tab c1
  obtain ⟨x0, c, hc, e', hruns⟩ := vM_runs c1 hc1 cp
  obtain ⟨hP⟩ := vM_isPolyT c1 cp x0 htab
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C, q, hinj, hTM⟩ :=
    RingCSP.Group3.stepped_singleTape (vM c1 cp x0)
  obtain ⟨c₀, hc₀, har⟩ := final_arith C q e' c hc
  refine ⟨c₀, hc₀, fun r hr d hd => ?_⟩
  obtain ⟨Cl, hCl⟩ := vLam_le c hc r d hr hd
  obtain ⟨c', e, har'⟩ := har Cl
  refine ⟨Γ, i1, i2, i3, i4, TM, enc, c', e, hinj, fun h I hh hI hdom harity => ?_⟩
  obtain ⟨t, Sz, ht, hSz, hrun⟩ := hruns h I hh hI
  obtain ⟨hL1, hL⟩ := hCl h I hh hI hdom harity
  refine ⟨vAns h I, vAns_eq_true h I, ?_⟩
  have hM := hTM _ _ _ _ hrun
  simp only [List.map_cons, List.map_nil] at hM
  refine Relation.RelatesWithinSteps.mono ?_ hM
  exact har' (vLam c h I) (vInput h I).length t Sz (vRate r d h)
    (vRate_nonneg r d h (by omega)) hL1 hL ht hSz

end RingCSP.Value
