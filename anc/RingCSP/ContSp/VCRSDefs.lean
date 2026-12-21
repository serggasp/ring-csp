module

public import RingCSP.ContSp.EngSegDefs
public import RingCSP.Chrom.ChDefs
public import RingCSP.Front.PolyTDefs

@[expose] public section

namespace RingCSP.ContSp

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSP.Unif RingCSP.Cont RingCSP.Value RingCSP.Chrom
  RingCSP.Front

/-! ### `cor:value` -/

/-- The environment of the value engine: the prepared data and the unary pad. -/
abbrev VPE : Type := VPrep × List Unit

/-- The register width actually used: `min N |pad|` (`= N` once the pad is full). -/
def vModE (e : VPE) : ℕ := min e.1.N e.2.length

/-- The oracle leaf value: `2^{K cost} mod 2^{min N |pad|}` (guarded in `oracleV`). -/
def vLf (e : VPE) (q : UO) : ℤ := (oracleV (vModE e) e.1.K e.1.dom e.1.R q : ℤ)

/-- The pad of length `N`, one cell per step. -/
def vPadM : Stepped VPrep (List Unit) :=
  Stepped.foldRange (fun p : VPrep => p.N) (Stepped.ofFun fun _ : VPrep × ℕ => ())
    (fun acc _ _ => () :: acc) (fun _ => [])

/-- The decision of `slpOut`: `2^{K h'} ≤ Z`, i.e. `K h' < size Z`. -/
def vDec (r : VPE × ℕ) : Bool := decide (r.1.1.K * r.1.1.h' < Nat.size r.2)

/-- The streaming core of `cor:value`: pad, evaluate, decide. -/
def vSegCore (c1 cp x0 : ℕ) : Stepped VPrep Bool :=
  Stepped.bind vPadM
    (Stepped.bind (segEvalM c1 cp x0 (fun e : VPE => vWord e.1) (fun e => 2 ^ vModE e) vLf)
      (Stepped.ofFun vDec))

/-- **The machine of `cor:value` in polynomial space** (`vM` with `vSegCore`). -/
def vSegM (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.branch vSel (Stepped.ofFun (id : Bool → Bool)) (vSegCore c1 cp x0))
    fun b => [b]

/-! ### `cor:chromatic` -/

/-- The small branch with `vSegM`. -/
def smallSM (c1 cp x0 : ℕ) : Stepped (CG × ℕ) Bool :=
  Stepped.mapOut (Stepped.mapIn colWord (vSegM c1 cp x0)) fun w => w.headD false

/-- The body (`bodyM` with `smallSM`). -/
def chBodySM (c1 cp x0 : ℕ) : Stepped (CG × ℕ) Bool :=
  Stepped.branch bodySel (Stepped.ofFun (id : Bool → Bool))
    (Stepped.branch id (smallSM c1 cp x0) largeM)

/-- The loop over `q` (`loopM` with `chBodySM`). -/
def chLoopSM (c1 cp x0 : ℕ) : Stepped CG (List Bool) :=
  Stepped.mapOut (Stepped.firstRange (fun g : CG => g.1 + 1) (chBodySM c1 cp x0) id)
    fun o => natWord (o.getD 0)

/-- **The machine of `cor:chromatic` in polynomial space** (`chM` with `vSegM`). -/
def chSegM (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.branch chSel (Stepped.ofFun (id : List Bool → List Bool)) (chLoopSM c1 cp x0)

/-! ### `cor:rates`(a) -/

/-- The code of a literal: `2 v + [positive]`. -/
def litCode (l : ℕ × Bool) : ℕ := 2 * l.1 + if l.2 then 1 else 0

/-- The data list: every clause as `|C| :: codes`. -/
def raDat (G : RCNF) : List ℕ := (G.map fun cl => cl.length :: cl.map litCode).flatten

/-- The scope of a clause: its distinct variables, in order of first occurrence. -/
def raScope (cl : List (ℕ × Bool)) : List ℕ := (cl.map Prod.fst).dedup

/-- The engine instance of the renamed formula on `n` variables (`n` unary). -/
def raB (t : List Unit × RCNF) : BCsp := (raDat t.2, t.1.map fun _ => 2, t.2.map raScope, [])

/-- The evaluator: `some 0` iff clause `k` is satisfied by the values of its scope. -/
def raEv (dat : List ℕ) (k : ℕ) (vals : List ℕ) : Option ℕ :=
  let cl := (splitTabs dat.length dat).getD k []
  let sc := (cl.map (· / 2)).dedup
  if cl.any (fun c => decide (vals.getD (sc.idxOf (c / 2)) 0 = c % 2)) then some 0 else none

/-- The selector: not a formula (`[]`), an empty clause (`natWord 0`), or the engine instance. -/
def raSel (w : List Bool) : List Bool ⊕ BCsp :=
  match frontW w with
  | none => .inl []
  | some t => if t.1 then .inl (natWord 0) else .inr (raB t.2)

/-- **The machine of `cor:rates`(a) in polynomial space**, on `encWord F`. -/
def raSM (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.branch raSel (Stepped.ofFun (id : List Bool → List Bool))
    (Stepped.mapOut (engSegM c1 cp x0 raEv) fun l => natWord (l.headD 0))

end RingCSP.ContSp
