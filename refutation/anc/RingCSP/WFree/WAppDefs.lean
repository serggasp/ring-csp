module

public import RingCSP.WFree.PtDefs

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.ContSp RingCSP.Cont.TM
  RingCSP.Cont.Y

/-! ### Pads -/

/-- The pad length `2n + 2` (`≥ padN n`, the vertices of the padded digraph). -/
def wPadLen (t : DigT) : ℕ := 2 * t.1 + 2

/-- Grow the pad, one cell per step. -/
def wPadLoop : Stepped DigT (List Unit) :=
  Stepped.foldRange wPadLen (Stepped.ofFun fun _ : DigT × ℕ => ()) (fun acc _ _ => () :: acc)
    (fun _ => [])

/-- The pad length `6n + 2` of `thm:subset-cycles` (`= wPadLen` of every `D_r`, `3n` vertices). -/
def wyPadLen (x : ℕ × VDigT) : ℕ := 6 * x.2.1.1 + 2

/-- Grow the pad, one cell per step. -/
def wyPadLoop : Stepped (ℕ × VDigT) (List Unit) :=
  Stepped.foldRange wyPadLen (Stepped.ofFun fun _ : (ℕ × VDigT) × ℕ => ())
    (fun acc _ _ => () :: acc) (fun _ => [])

/-! ### The coefficient of one degree -/

/-- The engine instance of `(P, r)` without a degree bound. -/
def tBCspW (P : Digraph) (r : List ℕ) : BCsp :=
  (P.nats ++ r, List.replicate (tNv P r) 2, (List.range (tZ P.n)).map (tScope P r), [])

/-- The engine instance of a state (the empty instance if `cOK` fails). -/
def cInstW (s : CSt) : BCsp :=
  if cOK s then tBCspW (cGraph s) (cGuess s) else ([], [], [], [])

/-- The coefficient of degree `e` of the counting polynomial of a context: the sum over the
branches and guesses of the engine's coefficient (`countCoreSM` with one coefficient). -/
def countCoefW (c1 cp x0 : ℕ) : Stepped (TC × ℕ) ℕ :=
  Stepped.foldWhile (fun z : TC × ℕ => (cStart z.1).map fun s => (s, z.2))
    (fun s : CSt × ℕ => (cNext s.1).map fun s' => (s', s.2))
    (Stepped.branch (fun s : CSt × ℕ => if cOK s.1 then Sum.inl s else Sum.inr s)
      (Stepped.mapIn (fun s : CSt × ℕ => (cInstW s.1, s.2)) (engPtM c1 cp x0 tEvG))
      (Stepped.ofFun fun _ : CSt × ℕ => (0 : ℕ)))
    (fun acc _ v => acc + v) (fun _ => 0)

/-- The number of degrees `n W + 1` of a context. -/
def nDeg (x : TC) : ℕ := x.1.1 * x.1.2.1 + 1

/-! ### `thm:tsp`, counts -/

/-- All counts, one degree at a time. -/
def countAllW (c1 cp x0 : ℕ) : Stepped TC (List ℕ) :=
  Stepped.foldRange nDeg (countCoefW c1 cp x0) (fun acc _ v => acc ++ [v]) (fun _ => [])

/-- **The W-free machine of `thm:tsp`, second statement.** -/
def countTopW (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn decDig (Stepped.bind wPadLoop (countAllW c1 cp x0))) encNats

/-! ### `thm:tsp`, minimum -/

/-- The first degree with a nonzero coefficient (streamed `firstNZ`). -/
def firstStep (acc : Option ℕ) (e v : ℕ) : Option ℕ :=
  if acc.isNone && v != 0 then some e else acc

/-- The least degree `≤ n W` with a nonzero count. -/
def firstNZW (c1 cp x0 : ℕ) : Stepped TC (Option ℕ) :=
  Stepped.foldRange nDeg (countCoefW c1 cp x0) firstStep (fun _ => none)

/-- The body on a container (`tBodySM` with `firstNZW`). -/
def tBodyW (c1 cp x0 : ℕ) : Stepped MQ (Option ℕ) :=
  Stepped.foldRange (fun q : MQ => (mG q).arcs.length)
    (Stepped.mapIn restrictCtx (firstNZW c1 cp x0))
    (fun acc _ v => optMin acc v) (fun _ => none)

/-- The minimisation core (`minCoreSM` with `tBodyW`). -/
def minCoreW (c1 cp x0 : ℕ) : Stepped TC (Option ℕ) :=
  Stepped.mapIn (fun x : TC => (x, tKPar x.1))
    (contFoldSM memHM (tBodyW c1 cp x0) optMin (fun _ => none))

/-- **The W-free machine of `thm:tsp`, first statement.** -/
def minTopW (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn decDig (Stepped.bind wPadLoop (minCoreW c1 cp x0))) optWord

/-! ### `thm:subset-cycles` -/

/-- The parameters of `yComb`: `(n, Σ vw, b)`. -/
abbrev YPar : Type := ℕ × ℕ × ℕ

/-- The parameters of a pair `(container, idx)`. -/
def yPar (p : (YC × List ℕ) × ℕ) : YPar :=
  ((toVDig p.1.1.1.2).G.n, vwSum (toVDig p.1.1.1.2), p.1.1.1.1)

/-- One degree of the streamed `yComb` (accumulator: the parameters and the running answer; for
`long` the first nonzero degree, mapped to `n − e` at the end by `yFin`). -/
def yStep (mode : YMode) (s : YPar × Option ℕ) (e v : ℕ) : YPar × Option ℕ :=
  if v = 0 then s
  else match mode with
    | .pc => (s.1, if s.2.isNone then some e else s.2)
    | .long => (s.1, if s.2.isNone then some e else s.2)
    | .orient =>
      if e / (s.1.2.1 + 1) ≤ s.1.2.2 then (s.1, optMax s.2 (some (s.1.2.1 - e % (s.1.2.1 + 1))))
      else s

/-- The answer of the streamed `yComb`. -/
def yFin (mode : YMode) (s : YPar × Option ℕ) : Option ℕ :=
  if mode = .long then s.2.map fun e => s.1.1 - e else s.2

/-- `yComb` of the counts of one `D_r`, one degree at a time. -/
def yLoopW (mode : YMode) (c1 cp x0 : ℕ) : Stepped ((YC × List ℕ) × ℕ) (Option ℕ) :=
  Stepped.mapIn (fun p : (YC × List ℕ) × ℕ => (yPar p, yCtxAt mode p))
    (Stepped.mapOut
      (Stepped.foldRange (fun z : YPar × TC => nDeg z.2)
        (Stepped.mapIn (fun w : (YPar × TC) × ℕ => (w.1.2, w.2)) (countCoefW c1 cp x0))
        (yStep mode) (fun z => (z.1, none)))
      (yFin mode))

/-- The body on a container (`yBodySM` with `yLoopW`). -/
def yBodyW (mode : YMode) (c1 cp x0 : ℕ) : Stepped (YC × List ℕ) (Option ℕ) :=
  Stepped.foldRange (fun q : YC × List ℕ => (yRootsG q.1).1.length * q.1.1.2.1.2.2.length)
    (yLoopW mode c1 cp x0) (fun acc _ v => yOp mode acc v) (fun _ => none)

/-- The core (`yCoreSM` with `yBodyW`). -/
def yCoreW (mode : YMode) (c1 cp x0 : ℕ) : Stepped YC (Option ℕ) :=
  Stepped.mapIn (fun c : YC => (c, tKPar c.1.2.1))
    (contFoldSM yMemM (yBodyW mode c1 cp x0) (yOp mode) (fun _ => none))

/-- **The W-free machine of `thm:subset-cycles` for one problem.** -/
def yTopW (mode : YMode) (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn (yDec mode) (Stepped.bind wyPadLoop (yCoreW mode c1 cp x0)))
    optWord

end RingCSP.WFree
