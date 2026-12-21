module

public import RingCSP.Sparse2.PSDefs
public import RingCSP.Cont.IODecode

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont

theorem PSDecode_eq (d j ρ i : ℕ) (I : SPInst) :
    psPre (encNats (d :: j :: ρ :: i :: I.nats)) = (d, j, ρ, i, (I.n, I.W, I.sets, I.wt)) := by
  have hS : RingCSP.Cont.parseSC I.nats = (I.n, I.W, I.sets, I.wt) := by
    have h := RingCSP.Cont.toSC_parseSC (⟨I.n, I.W, I.sets, I.wt⟩ : RingCSPSpecCont.SCInst)
    exact congrArg (fun s : RingCSPSpecCont.SCInst => (s.n, s.W, s.sets, s.wt)) h
  have hdec : RingCSP.Group3.decNats (encNats (d :: j :: ρ :: i :: I.nats)) =
      d :: j :: ρ :: i :: I.nats :=
    RingCSP.Group3.decNats_encNats _
  unfold psPre
  dsimp only
  rw [hdec]
  show (d, j, ρ, i, RingCSP.Cont.parseSC (I.nats)) = _
  rw [hS]

end RingCSP.Sparse2
