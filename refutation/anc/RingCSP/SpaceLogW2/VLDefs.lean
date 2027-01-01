module

public import RingCSP.SpecSpaceLogW2
public import RingCSP.WFree.PtDefs

@[expose] public section

namespace RingCSP.SpaceLogW2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Cont RingCSP.Value RingCSP.WFree

/-- The reduced instance of the prepared data, in the input format of `cor:value`. -/
def vlInst (p : VPrep) : VInst :=
  ⟨p.dom.length, p.dom, p.R.map fun c => (⟨c.1, c.2⟩ : VConstr)⟩

/-- The evaluator data: `0 :: (vlInst p).nats` (decoded by `parseV`). -/
def vlDat (p : VPrep) : List ℕ := 0 :: (vlInst p).nats

/-- The evaluator: the capped cost `costQ dom R (k, vals)` of constraint `k`, with `(dom, R)`
decoded from the data. -/
def vlEv (dat : List ℕ) (k : ℕ) (vals : List ℕ) : Option ℕ :=
  some (costQ (parseV dat).2.2.1 (parseV dat).2.2.2 (k, vals))

/-- The engine instance of the prepared data (no degree bound). -/
def vlBC (p : VPrep) : BCsp := (vlDat p, p.sd.dom, p.sd.sc, [])

/-- The number of rounds `(|R| − 1) h' + 1`: the degrees `h', …, |R| h'`. -/
def vlLen (p : VPrep) : ℕ := (p.R.length - 1) * p.h' + 1

/-- Round `i`: the coefficient of degree `h' + i` of the capped generating polynomial. -/
def vlRound (c1 cp x0 : ℕ) : Stepped (VPrep × ℕ) ℕ :=
  Stepped.mapIn (fun z : VPrep × ℕ => (vlBC z.1, z.1.h' + z.2)) (engPtM c1 cp x0 vlEv)

/-- The accumulator: `true` once a round returns a nonzero coefficient. -/
def vlAcc (acc : Bool) (_ : ℕ) (v : ℕ) : Bool := acc || decide (v ≠ 0)

/-- The loop over the degrees `h', …, |R| h'`. -/
def vlLoopM (c1 cp x0 : ℕ) : Stepped VPrep Bool :=
  Stepped.foldRange vlLen (vlRound c1 cp x0) vlAcc (fun _ => false)

/-- **The machine of `cor:value` with space polynomial in the input size.** -/
def vlM (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.branch vSel (Stepped.ofFun (id : Bool → Bool)) (vlLoopM c1 cp x0))
    fun b => [b]

end RingCSP.SpaceLogW2
