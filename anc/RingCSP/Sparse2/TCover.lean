module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.Sparse2.TMain
public import RingCSP.Sparse2.TPack
public import RingCSP.Sparse2.TValSpec
public import RingCSP.Sparse2.TPrep
public import RingCSP.Sparse2.TCovPrep
public import RingCSP.Sparse2.TSize
public import RingCSP.Sparse2.TPolyT
public import RingCSP.WFree.BridgeW
public import RingCSP.Unif.UKC1
public import RingCSP.Unif.UPTabPolyT

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

theorem TCover_main : ThmPackingCoverSpace := by
  intro d hd
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, hx0, C, hrun⟩ := TMain_runs d hd c1 hc1 cp
  obtain ⟨CS, hCS⟩ := TSize_cov d
  obtain ⟨-, ⟨hP⟩⟩ := TPolyT_top d c1 cp x0 hx0 htab
  obtain ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, c', e', hinj, hTM⟩ :=
    io_bridge_space2 (tpCovTopM d c1 cp x0) ((C : ℝ) + 1) (by positivity) (C * (CS + 3) ^ C)
      ((CS + 2) * C)
  refine ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, c', e', hinj, ?_⟩
  intro I hwf hA
  obtain ⟨hdec, hwf', hA', hk, hW', -, hiff⟩ := TCovPrep_spec d I hwf hA
  obtain ⟨hok, -, hlen, -, hwt, hW, hpk, hwe⟩ := TPrep_spec d (by omega) (packT (covToPack I)) hwf' hA'
  set J := tpInst d (packT (covToPack I)) with hJ
  have hw : ∀ w ∈ piWt J, w ≤ piW J := by
    rw [hwt, hW]; exact hwf'.2
  obtain ⟨T, S, hr, hT, hS⟩ := hrun I.k J hok (fun A hA' => (hlen A hA').le) hw
  have hrTop : (tpCovTopM d c1 cp x0).Runs (encNats I.nats) T S
      (natWord (tpVal (tcOf d (I.k, J)))) := by
    have h1 : (tpMainM d c1 cp x0).Runs (tpCovIn d (encNats I.nats)) T S
        (tpVal (tcOf d (I.k, J))) := by
      rw [hdec]; exact hr
    exact Stepped.mapOut_runs (Stepped.mapIn_runs h1)
  have hsz := hCS (encNats I.nats)
  rw [hdec] at hsz
  have hsz' : size (I.k, J) + piN J ≤ CS * ((encNats I.nats).length + 1) ^ CS := by
    simp only at hsz; omega
  have hWJ : piW J ≤ I.W * ((encNats I.nats).length + 1) := by
    rw [hW]; exact hW'
  obtain ⟨hTb, hSb⟩ := TPack_bounds d C CS (encNats I.nats).length I.W I.k T S J hsz' hWJ hT hS
  have hio := hTM (encNats I.nats) (natWord (tpVal (tcOf d (I.k, J)))) (pkRate d I.k)
    ((encNats I.nats).length + I.W) (encNats I.nats).length T S (TJRuns_pk_nonneg d I.k) le_rfl
    (by omega) hrTop (by simpa [add_assoc, add_comm, add_left_comm] using hTb) hSb
  refine ⟨tpVal (tcOf d (I.k, J)), ?_, ?_⟩
  · have hm := TValSpec_isMax (tcOf d (I.k, J)) (TMain_ok d hd I.k J hok)
    have hk' : (packT (covToPack I)).1 = I.k := hk
    have e1 : (fun F => (toSP (tcI (tcOf d (I.k, J)))).IsPackIn
        (Finset.Icc 1 (piN (tcI (tcOf d (I.k, J))))) F ∧
        F.card ≤ tcK (tcOf d (I.k, J))) = (covToPack I).IsPacking := by
      funext F
      have h := hpk F
      rw [toPack_packT, hk'] at h
      exact propext h.symm
    have e2 : (toSP (tcI (tcOf d (I.k, J)))).weight = (covToPack I).weight := by
      funext F; exact (hwe F).symm
    rw [e1, e2] at hm
    exact (hiff _).1 hm
  · unfold pkBound
    simpa [add_assoc] using hio

end RingCSP.Sparse2
