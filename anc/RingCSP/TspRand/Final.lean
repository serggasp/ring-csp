module

public import RingCSP.TspRand.FArith
public import RingCSP.TspRand.RTopRuns
public import RingCSP.TspRand.RTopPolyT
public import RingCSP.TspRand.RMinLam
public import RingCSP.TspRand.ROneSided
public import RingCSP.TspRand.RProb
public import RingCSP.WFree.BridgeW
public import RingCSP.Unif.UKC1
public import RingCSP.Unif.UPTabPolyT

@[expose] public section

namespace RingCSP.TspRand

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecSpace2 RingCSPSpecSpace3 RingCSPSpecTspRand
  RingCSP.Cont RingCSP.ContSp RingCSP.WFree

/-- **`prop:tsp-randomised`.** -/
theorem prop_tsp_randomised : PropTspRandomised := by
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, hx0, c', hc', c, e, hrun⟩ := rTop_runs c1 hc1 cp
  obtain ⟨hP⟩ := rTop_isPolyT c1 cp x0 hx0 htab
  obtain ⟨c₀, hc₀, cL, hlam⟩ := rMinLam_le c' hc'
  set C : ℕ := cL * cL + 1 with hCdef
  obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, hTM⟩ :=
    io_bridge_space2 (rTop c1 cp x0) (((e + 1 : ℕ) : ℝ) * (2 * c₀))
      (mul_pos (by positivity) (by linarith)) (c * (2 * C) ^ e) ((C + 1) * e)
  refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, ?_⟩
  intro G hwf hn
  refine ⟨fun ρ => rAns G (rhoList ρ), fun ρ => ⟨?_, ?_⟩, rAns_prob G hwf hn⟩
  · exact rAns_oneSided G hwf hn (rhoList ρ) (rhoList_lt ρ)
  · obtain ⟨T, S, hr, hT, hS⟩ := hrun G hwf hn ρ
    have hwf' : (gW G (rhoList ρ)).WellFormed := gW_wf G hwf (rhoList ρ) (rhoList_lt ρ)
    have hL := hlam (gW G (rhoList ρ)) hwf' hn
    have hΛ := fa_lam_sq (rMinLam c' (gW G (rhoList ρ)))
      (G.n + G.W + (randWord G ρ).length) cL C c₀ (trRate G.n) le_rfl hL
    have hT' := fa_arith c C e (2 * c₀) (trRate G.n) (trRate_nonneg G.n) (by linarith)
      (rMinLam c' (gW G (rhoList ρ)) ^ 2) (G.n + G.W + (randWord G ρ).length) T hT hΛ
    have hS' := fa_space c C e (G.n + (randWord G ρ).length) S (by omega) hS
    have hfin := hTM (randWord G ρ) (optWord (rAns G (rhoList ρ))) (trRate G.n)
      (G.n + G.W + (randWord G ρ).length) (G.n + (randWord G ρ).length) T S
      (trRate_nonneg G.n) (by omega) (by omega) hr hT' hS'
    unfold trBound wfSpace
    have hB : G.n + (randWord G ρ).length + G.W + 1 = G.n + G.W + (randWord G ρ).length + 1 := by
      omega
    rw [hB]
    exact hfin

end RingCSP.TspRand
