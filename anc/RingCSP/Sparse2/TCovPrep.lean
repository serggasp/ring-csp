module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.Cont.PCover
public import RingCSP.Cont.PMPrep
public import RingCSP.Cont.IODecode

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

theorem TCovPrep_spec (d : ℕ) (I : CovInst) (hI : I.WellFormed)
    (hd : ∀ i < I.m, (I.setOf i).card ≤ d) :
    tpCovIn d (encNats I.nats) = (I.k, tpInst d (packT (covToPack I))) ∧
      (covToPack I).WellFormed ∧ (∀ i < (covToPack I).m, ((covToPack I).setOf i).card ≤ d) ∧
      (covToPack I).k = I.k ∧ (covToPack I).W ≤ I.W * ((encNats I.nats).length + 1) ∧
      (encNats (covToPack I).nats).length ≤ 4 ^ (d + 1) * ((encNats I.nats).length + 1) ^ 3 ∧
      ∀ v : ℕ, IsMax v (covToPack I).IsPacking (covToPack I).weight ↔ IsMax v I.Feasible I.value := by
  have hc : tpCovIn d (encNats I.nats) = (I.k, tpInst d (packT (covToPack I))) := by
    unfold tpCovIn
    rw [decCov_enc, covTrunc_eq d I hd]
    rfl
  exact ⟨hc, covToPack_wf I hI, covToPack_card d I hd, covToPack_k I, covToPack_W I,
    covToPack_len d I hd, covToPack_isMax I hI⟩

end RingCSP.Sparse2
