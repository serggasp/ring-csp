module

public import RingCSP.Sparse2.PPDefs
public import RingCSP.Cont.IODecode

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem PPDecode_eq (d ρ : ℕ) (g : List ℕ) (I : SPInst) :
    ppPre (encNats (d :: ρ :: g.length :: g ++ I.nats)) = (d, ρ, g, (I.n, I.W, I.sets, I.wt)) := by
  have hS : RingCSP.Cont.parseSC I.nats = (I.n, I.W, I.sets, I.wt) := by
    have h := RingCSP.Cont.toSC_parseSC (⟨I.n, I.W, I.sets, I.wt⟩ : RingCSPSpecCont.SCInst)
    exact congrArg (fun s : RingCSPSpecCont.SCInst => (s.n, s.W, s.sets, s.wt)) h
  have hdec : RingCSP.Group3.decNats (encNats (d :: ρ :: g.length :: g ++ I.nats)) =
      d :: ρ :: g.length :: g ++ I.nats :=
    RingCSP.Group3.decNats_encNats _
  have hn : (d :: ρ :: g.length :: g ++ I.nats).getD 2 0 = g.length := rfl
  have hg : ((d :: ρ :: g.length :: g ++ I.nats).drop 3).take ((d :: ρ :: g.length :: g ++ I.nats).getD 2 0) = g := by
    rw [hn, show (d :: ρ :: g.length :: g ++ I.nats).drop 3 = g ++ I.nats from rfl]
    exact List.take_left
  have hd : (d :: ρ :: g.length :: g ++ I.nats).drop (3 + (d :: ρ :: g.length :: g ++ I.nats).getD 2 0) = I.nats := by
    rw [hn, show 3 + g.length = (d :: ρ :: g.length :: g).length from by simp only [List.length_cons]; omega]
    exact List.drop_left
  unfold ppPre
  dsimp only
  rw [hdec, hg, hd, hS]
  rfl

end RingCSP.Sparse2
