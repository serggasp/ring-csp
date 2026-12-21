module

public import RingCSP.ContSp.EngSegDefs
public import RingCSP.ContSp.KSDefs
public import RingCSP.Cont.SCMDefs
public import RingCSP.Cont.TMDefs
public import RingCSP.Cont.YMDefs

@[expose] public section

namespace RingCSP.ContSp

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.SC RingCSP.Cont.TM RingCSP.Cont.Y

/-! ### `thm:setcover` -/

/-- The sparse solver with the streaming engine (`scBodyM` with `engSegM`). -/
def scBodySM (c1 cp x0 : ℕ) : Stepped (SCC × List ℕ) (Option ℕ) :=
  Stepped.foldWhile
    (fun q : SCC × List ℕ => some (((subT q.1.1 q.2, q.1.2),
      (scBoundsP (toSC (subT q.1.1 q.2)) q.1.2).map fun _ => 0) : GSt))
    (fun s : GSt => (nextBL (scBoundsP (toSC s.1.1) s.1.2) s.2).map fun r => (s.1, r))
    (Stepped.mapOut
      (Stepped.branch (fun s : GSt => if scValidP (toSC s.1.1) s.1.2 s.2 then Sum.inl s else Sum.inr s)
        (Stepped.mapIn (fun s : GSt => scBP (toSC s.1.1) s.1.2 s.2) (engSegM c1 cp x0 scEv))
        (Stepped.ofFun fun _ : GSt => ([] : List ℕ)))
      firstNZ)
    (fun acc _ v => optMin acc v) (fun _ => none)

/-- The core: DP below `n0`, else the containers one at a time (`scCoreM` with `contFoldSM`). -/
def scCoreSM (c1 cp x0 n0 : ℕ) : Stepped SCC (Option ℕ) :=
  Stepped.branch (fun c : SCC => if c.1.1 < n0 then Sum.inl c else Sum.inr c)
    scDPM
    (Stepped.mapIn (fun c : SCC => (c, scKPar c.1))
      (contFoldSM scMemM (scBodySM c1 cp x0) optMin (fun _ => none)))

/-- **The machine of `thm:setcover` in polynomial space.** -/
def scTopSM (c1 cp x0 n0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn decSC (Stepped.bind padLoop (scCoreSM c1 cp x0 n0))) optWord

/-! ### `thm:tsp` -/

/-- The counting core with the streaming engine (`countCoreM` with `engSegM`). -/
def countCoreSM (c1 cp x0 : ℕ) : Stepped TC (List ℕ) :=
  Stepped.foldWhile cStart cNext
    (Stepped.branch (fun s : CSt => if cOK s then Sum.inl s else Sum.inr s)
      (Stepped.mapIn cInst (engSegM c1 cp x0 tEvG))
      (Stepped.ofFun fun _ : CSt => ([] : List ℕ)))
    (fun acc _ v => vecAdd acc v) cZero

/-- The counts of weight `0, …, n W` (`countM` with `countCoreSM`). -/
def countSM (c1 cp x0 : ℕ) : Stepped TC (List ℕ) :=
  Stepped.bind (countCoreSM c1 cp x0)
    (Stepped.ofFun fun p : TC × List ℕ => p.2.take (p.1.1.1 * p.1.1.2.1 + 1))

/-- **The machine of `thm:tsp`, second statement, in polynomial space.** -/
def countTopSM (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn decDig (Stepped.bind tPadLoop (countSM c1 cp x0))) encNats

/-- The body on a container (`TM.bodyM` with `countSM`). -/
def tBodySM (c1 cp x0 : ℕ) : Stepped MQ (Option ℕ) :=
  Stepped.foldRange (fun q : MQ => (mG q).arcs.length)
    (Stepped.mapIn restrictCtx (Stepped.mapOut (countSM c1 cp x0) firstNZ))
    (fun acc _ v => optMin acc v) (fun _ => none)

/-- The minimisation core (`minCoreM` with `contFoldSM`). -/
def minCoreSM (c1 cp x0 : ℕ) : Stepped TC (Option ℕ) :=
  Stepped.mapIn (fun x : TC => (x, tKPar x.1))
    (contFoldSM memHM (tBodySM c1 cp x0) optMin (fun _ => none))

/-- **The machine of `thm:tsp`, first statement, in polynomial space.** -/
def minTopSM (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn decDig (Stepped.bind tPadLoop (minCoreSM c1 cp x0))) optWord

/-! ### `thm:subset-cycles` -/

/-- The body on a container (`yBodyM` with `countSM`). -/
def yBodySM (mode : YMode) (c1 cp x0 : ℕ) : Stepped (YC × List ℕ) (Option ℕ) :=
  Stepped.foldRange (fun q : YC × List ℕ => (yRootsG q.1).1.length * q.1.1.2.1.2.2.length)
    (Stepped.bind (Stepped.mapIn (yCtxAt mode) (countSM c1 cp x0))
      (Stepped.ofFun fun p : ((YC × List ℕ) × ℕ) × List ℕ =>
        yComb (toVDig p.1.1.1.1.2) mode p.1.1.1.1.1 p.2))
    (fun acc _ v => yOp mode acc v) (fun _ => none)

/-- The core (`yCoreM` with `contFoldSM`). -/
def yCoreSM (mode : YMode) (c1 cp x0 : ℕ) : Stepped YC (Option ℕ) :=
  Stepped.mapIn (fun c : YC => (c, tKPar c.1.2.1))
    (contFoldSM yMemM (yBodySM mode c1 cp x0) (yOp mode) (fun _ => none))

/-- **The machine of `thm:subset-cycles` for one problem, in polynomial space.** -/
def yTopSM (mode : YMode) (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn (yDec mode) (Stepped.bind yPadLoop (yCoreSM mode c1 cp x0)))
    optWord

end RingCSP.ContSp
