module

public import RingCSP.TspRand.RDefs

@[expose] public section

namespace RingCSP.TspRand

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.ContSp RingCSP.Cont.TM
  RingCSP.WFree

/-! ## Decoding -/

/-- Decode the input: the digraph with the new weights (a tuple). -/
def decR (w : List Bool) : DigT :=
  ofDig (gW (toDig (parseDigRest (RingCSP.Group3.decNats w)).1) (parseDigRest (RingCSP.Group3.decNats w)).2)

/-! ## The coefficient of one degree -/

/-- The state of the guess loop: the context and the current list. -/
abbrev RSt : Type := TC × List ℕ

/-- The loop bounds: `z²` entries `≤ n` (guarded). -/
def rBoundsS (x : TC) : List ℕ :=
  if nOK x then List.replicate (tZ (toDig x.1).n * tZ (toDig x.1).n) (toDig x.1).n else []

/-- The start of the loop: all entries `0` (no iteration if the guard fails). -/
def rStart (x : TC) : Option RSt :=
  if nOK x then some (x, (rBoundsS x).map fun _ => 0) else none

/-- The next list. -/
def rNext (s : RSt) : Option RSt := (SC.nextBL (rBoundsS s.1) s.2).map fun v => (s.1, v)

/-- The engine runs on a state: guard and a good guess. -/
def rOK (s : RSt) : Bool :=
  if nOK s.1 then decide (rGood (toDig s.1.1) s.2) else false

/-- The engine instance of a state (the empty instance if `rOK` fails). -/
def rInst (s : RSt) : BCsp := if rOK s then rBCsp (toDig s.1.1) s.2 else ([], [], [], [])

/-- The coefficient of degree `e`: the sum over the good guesses of the engine's coefficient. -/
def rCoefW (c1 cp x0 : ℕ) : Stepped (TC × ℕ) ℕ :=
  Stepped.foldWhile (fun z : TC × ℕ => (rStart z.1).map fun s => (s, z.2))
    (fun s : RSt × ℕ => (rNext s.1).map fun s' => (s', s.2))
    (Stepped.branch (fun s : RSt × ℕ => if rOK s.1 then Sum.inl s else Sum.inr s)
      (Stepped.mapIn (fun s : RSt × ℕ => (rInst s.1, s.2)) (engPtM c1 cp x0 rEvG))
      (Stepped.ofFun fun _ : RSt × ℕ => (0 : ℕ)))
    (fun acc _ v => acc + v) (fun _ => 0)

/-! ## The least odd degree, the body, the core -/

/-- Keep the first degree with an odd coefficient. -/
def oddStep (acc : Option ℕ) (e v : ℕ) : Option ℕ :=
  if acc.isNone && v % 2 == 1 then some e else acc

/-- The least degree `≤ n W` with an odd coefficient (streamed). -/
def firstOddW (c1 cp x0 : ℕ) : Stepped TC (Option ℕ) :=
  Stepped.foldRange nDeg (rCoefW c1 cp x0) oddStep (fun _ => none)

/-- The body on a container: `firstOddW` on the restriction to `insert i K`, `optMin`. -/
def rBodyW (c1 cp x0 : ℕ) : Stepped MQ (Option ℕ) :=
  Stepped.foldRange (fun q : MQ => (mG q).arcs.length)
    (Stepped.mapIn restrictCtx (firstOddW c1 cp x0))
    (fun acc _ v => optMin acc v) (fun _ => none)

/-- The core: the containers (`memHM`), `rBodyW` on each, `optMin`. -/
def rCoreW (c1 cp x0 : ℕ) : Stepped TC (Option ℕ) :=
  Stepped.mapIn (fun x : TC => (x, tKPar x.1))
    (contFoldSM memHM (rBodyW c1 cp x0) optMin (fun _ => none))

/-- Divide the least degree by `B = 2 n M + 1`. -/
def rDiv (p : TC × Option ℕ) : Option ℕ :=
  p.2.map fun j => j / bMul p.1.1.1 p.1.1.2.2.length

/-- **The machine of `prop:tsp-randomised`** (step machine; single tape via the bridge). -/
def rTop (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut
    (Stepped.mapIn decR (Stepped.bind wPadLoop (Stepped.bind (rCoreW c1 cp x0)
      (Stepped.ofFun rDiv))))
    optWord

end RingCSP.TspRand
