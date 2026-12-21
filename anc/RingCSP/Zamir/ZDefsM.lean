module

public import RingCSP.Zamir.ZDefs
public import ToTuring.Lib.Nat1

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC
  RingCSP.SpaceLogW

/-- The state of the outer loop: the instance and the outer list. -/
abbrev ZO : Type := LECT × List ℕ

/-- The state of the inner loop: the outer state and the inner list. -/
abbrev ZI : Type := ZO × List ℕ

/-- The inverse of `optWord`: `[]` is `none`, `b :: w` is `some (bval w)`. -/
def decOpt (w : List Bool) : Option ℕ :=
  if w.length = 0 then none else some (Groundwork.PolyT.bval (w.drop 1))

/-- The input word of `scTopW` for a parameter pair. -/
def zEnc (z : ZI) : List Bool := encNats (zInst z.1.1 z.1.2 z.2).nats

/-- The candidate of the output word of `scTopW`. -/
def zCandF (p : ZI × List Bool) : Option ℕ := zCand p.1.1.1 p.1.1.2 (decOpt p.2)

/-- **One parameter pair**: `thm:setcover`'s machine on the instance, then the candidate. -/
def zSolveM (c1 cp x0 n0 : ℕ) : Stepped ZI (Option ℕ) :=
  Stepped.bind (Stepped.mapIn zEnc (scTopW c1 cp x0 n0)) (Stepped.ofFun zCandF)

/-- The loop over the inner lists of an outer list. -/
def zInnerM (c1 cp x0 n0 : ℕ) : Stepped ZO (Option ℕ) :=
  Stepped.foldWhile (fun o : ZO => some ((o, (inB o.1 o.2).map fun _ => 0) : ZI))
    (fun z : ZI => (nextBL (inB z.1.1 z.1.2) z.2).map fun r' => (z.1, r'))
    (zSolveM c1 cp x0 n0) (fun acc _ v => optMin acc v) (fun _ => none)

/-- The body of the outer loop: the inner loop for a kept profile, else `none`. -/
def zBodyM (c1 cp x0 n0 : ℕ) : Stepped ZO (Option ℕ) :=
  Stepped.branch (fun o : ZO => if zGood o.1 o.2 then Sum.inl o else Sum.inr o)
    (zInnerM c1 cp x0 n0) (Stepped.ofFun fun _ : ZO => (none : Option ℕ))

/-- The loop over the outer lists. -/
def zCoreM (c1 cp x0 n0 : ℕ) : Stepped LECT (Option ℕ) :=
  Stepped.foldWhile (fun t : LECT => some ((t, (outB t).map fun _ => 0) : ZO))
    (fun o : ZO => (nextBL (outB o.1) o.2).map fun r => (o.1, r))
    (zBodyM c1 cp x0 n0) (fun acc _ v => optMin acc v) (fun _ => none)

/-- **The machine of the last row of `tab:further`.** -/
def zTop (c1 cp x0 n0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn decLEC (zCoreM c1 cp x0 n0)) optWord

end RingCSP.Zamir
