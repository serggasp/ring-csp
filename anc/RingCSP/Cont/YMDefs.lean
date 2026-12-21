module

public import RingCSP.Cont.YDefs
public import RingCSP.Cont.TMDefs

@[expose] public section

namespace RingCSP.Cont.Y

open Finset RingCSPSpecCont RingCSPSpecUniform RingCSP.Cont RingCSP.Cont.TM Groundwork

/-- The fold operation of a mode. -/
def yOp (mode : YMode) : Option ℕ → Option ℕ → Option ℕ :=
  if mode = .pc then optMin else optMax

/-- The budget seen by the machine: `b` for Orienteering, 0 otherwise. -/
def yB (mode : YMode) (b : ℕ) : ℕ := if mode = .orient then b else 0

/-- The input word of the machine. -/
def yInput (mode : YMode) (b : ℕ) (I : VDigraph) : List Bool :=
  if mode = .orient then encNats (b :: I.nats) else encNats I.nats

/-- The decoder: `(b, instance)`. -/
def yDec (mode : YMode) (w : List Bool) : ℕ × VDigT :=
  if mode = .orient then decOri w else (0, decVDig w)

/-- The context. -/
abbrev YC : Type := (ℕ × VDigT) × List Unit

/-- `yW` of a tuple. -/
def yWT (x : ℕ × VDigT) : ℕ := (x.2.2.1.sum + 1) * (x.2.1.2.1 + 1)

/-- The pad length `(6n + 2)(yW + 1)` (`= tPadLen` of every `D_r`). -/
def yPadLen (x : ℕ × VDigT) : ℕ := (6 * x.2.1.1 + 2) * (yWT x + 1)

/-- Grow the pad, one cell per step. -/
def yPadLoop : Stepped (ℕ × VDigT) (List Unit) :=
  Stepped.foldRange yPadLen (Stepped.ofFun fun _ : (ℕ × VDigT) × ℕ => ()) (fun acc _ _ => () :: acc)
    (fun _ => [])

/-- The guard: `n ≤ |pad|`. -/
def yOK (c : YC) : Bool := decide (c.1.2.1.1 ≤ c.2.length)

/-- The roots and bypass flag, guarded. -/
def yRootsG (c : YC) : List ℕ × Bool := if yOK c then yRoots (toVDig c.1.2) else ([], false)

/-- The membership machine on the digraph of the context. -/
def yMemM : Stepped (YC × List ℕ) Bool :=
  Stepped.mapIn (fun q : YC × List ℕ => (((q.1.1.2.1, q.1.2) : TC), q.2)) memHM

/-- The counting context of the pair number `idx` of the container `K` (guarded). -/
def yCtxAt (mode : YMode) (p : (YC × List ℕ) × ℕ) : TC :=
  let c := p.1.1
  let m := c.1.2.1.2.2.length
  if yOK c ∧ 0 < m then
    (ofDig (yD (toVDig c.1.2) mode ((yRootsG c).1.getD (p.2 / m) 0) (yRootsG c).2
      (insert (p.2 % m) p.1.2.toFinset)), c.2)
  else ((0, 0, []), c.2)

/-- The body on a container: all (root, arc) pairs, `countM`, `yComb`, `yOp`. -/
def yBodyM (mode : YMode) (c1 cp x0 : ℕ) : Stepped (YC × List ℕ) (Option ℕ) :=
  Stepped.foldRange (fun q : YC × List ℕ => (yRootsG q.1).1.length * q.1.1.2.1.2.2.length)
    (Stepped.bind (Stepped.mapIn (yCtxAt mode) (countM c1 cp x0))
      (Stepped.ofFun fun p : ((YC × List ℕ) × ℕ) × List ℕ =>
        yComb (toVDig p.1.1.1.1.2) mode p.1.1.1.1.1 p.2))
    (fun acc _ v => yOp mode acc v) (fun _ => none)

/-- The core: containers with `yMemM`, `yBodyM` on each, `yOp`. -/
def yCoreM (mode : YMode) (c1 cp x0 : ℕ) : Stepped YC (Option ℕ) :=
  Stepped.mapIn (fun c : YC => (c, tKPar c.1.2.1))
    (contFoldM yMemM (yBodyM mode c1 cp x0) (fun acc _ v => yOp mode acc v) (fun _ => none))

/-- The machine of `thm:subset-cycles` for one problem: decode, pad, core, write `optWord`. -/
def yTopM (mode : YMode) (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn (yDec mode) (Stepped.bind yPadLoop (yCoreM mode c1 cp x0)))
    optWord

/-! ## Pure form and measure -/

/-- The digraph `D_r` of the pair number `idx` of the container `K` (unguarded). -/
def yDAt (I : VDigraph) (mode : YMode) (K : Finset ℕ) (idx : ℕ) : Digraph :=
  yD I mode ((yRoots I).1.getD (idx / I.G.arcs.length) 0) (yRoots I).2
    (insert (idx % I.G.arcs.length) K)

/-- The machine's answer as a function (counts by `hamCounts`). -/
noncomputable def yAnswerM (I : VDigraph) (mode : YMode) (b : ℕ) : Option ℕ :=
  (contsSpec I.G.arcs.length (hEll I.G.n) (hD I.G.n) (memH I.G)).foldl (fun acc K =>
    yOp mode acc ((List.range ((yRoots I).1.length * I.G.arcs.length)).foldl (fun acc' idx =>
      yOp mode acc' (yComb I mode b (yDAt I mode K idx).hamCounts)) none)) none

/-- The measure of a run: the container part (as `TM.tMinLam`) plus the counting measures of all
`D_r` (phase TM). -/
noncomputable def yLam (c : ℝ) (I : VDigraph) (mode : YMode) : ℕ :=
  ((dfsList I.G.arcs.length (hEll I.G.n) (memH I.G)).length + 1) *
      (I.G.arcs.length + hEll I.G.n + hD I.G.n + 2) *
      (I.G.arcs.length + 2) ^ (2 * hEll I.G.n + 2) +
    ((contsSpec I.G.arcs.length (hEll I.G.n) (hD I.G.n) (memH I.G)).map fun K =>
      ((List.range ((yRoots I).1.length * I.G.arcs.length)).map fun idx =>
        tCountLam c (padG (yDAt I mode K idx))).sum).sum

end RingCSP.Cont.Y
