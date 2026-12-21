module

public import RingCSP.Sparse2.PSDefs

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree
  RingCSP.Cont RingCSP.Cont.Pack

/-! ## Preparation -/

/-- The prepared instance: compressed, padded to `d` elements, shifted to `[n]`. -/
def tpInst (d : ℕ) (t : SCT) : PI :=
  (pbound d (compressSets t.2.2.1), t.2.1,
    (psetsL d (compressSets t.2.2.1)).map (fun A => A.map (· + 1)), t.2.2.2)

/-- The packing input `(k, I)` of a word. -/
def tpPackIn (d : ℕ) (x : List Bool) : ℕ × PI := ((decSC x).1, tpInst d (decSC x))

/-- The packing input `(k, I)` of a coverage word. -/
def tpCovIn (d : ℕ) (x : List Bool) : ℕ × PI :=
  ((covToPack (covTrunc d (toCov (decCov x)))).k,
    tpInst d (packT (covToPack (covTrunc d (toCov (decCov x))))))

/-- `[1, …, N]` from the pad. -/
def rangeP (pad : List Unit) (N : ℕ) : List ℕ := (pad.take N).zipIdx.map fun p => p.2 + 1

/-! ## The family evaluator -/

/-- The engine instance of the family `F` (no degree pad). -/
def tpFamB (I : PI) (j : ℕ) (F : List ℕ) : BCsp := famBCsp (piSets I) (piWt I) j [] F

/-- The family evaluator on `((I, j), F)`: the largest `a < B` with `[t^{a + jB}] ≠ 0`. -/
def famEvM (c1 cp x0 : ℕ) : Stepped ((PI × ℕ) × List ℕ) (Option ℕ) :=
  Stepped.foldRange (fun z : (PI × ℕ) × List ℕ => bigBL (piWt z.1.1) z.2)
    (Stepped.mapIn (fun p : ((PI × ℕ) × List ℕ) × ℕ =>
        (tpFamB p.1.1.1 p.1.1.2 p.1.2, p.2 + p.1.1.2 * bigBL (piWt p.1.1.1) p.1.2))
      (engPtM c1 cp x0 tabEv))
    (fun acc a v => if v = 0 then acc else some a) (fun _ => none)

/-- The value of `famEvM` (pure). -/
def famVal (I : PI) (j : ℕ) (F : List ℕ) : Option ℕ :=
  (List.range (bigBL (piWt I) F)).foldl (fun acc a =>
    if gfCoef tabEv (tpFamB I j F) (a + j * bigBL (piWt I) F) = 0 then acc else some a) none

/-! ## One `j` -/

/-- The context `(pad, I, d, k, b, Pn)`. -/
abbrev TC : Type := List Unit × PI × ℕ × ℕ × ℕ × ℕ

/-- The pad. -/
def tcPad (z : TC) : List Unit := z.1
/-- The instance. -/
def tcI (z : TC) : PI := z.2.1
/-- `d`. -/
def tcD (z : TC) : ℕ := z.2.2.1
/-- `k`. -/
def tcK (z : TC) : ℕ := z.2.2.2.1
/-- `b`. -/
def tcB (z : TC) : ℕ := z.2.2.2.2.1
/-- The least prime `> n`. -/
def tcPn (z : TC) : ℕ := z.2.2.2.2.2

/-- `ρ = max(⌊j/b⌋, ⌈log₂(dj)⌉)`. -/
def tpRho (d b j : ℕ) : ℕ := max (j / b) (Nat.clog 2 (d * j))

/-- The small case `j < 2ρ`. -/
def tpSmall (d b j : ℕ) : Bool := decide (j < 2 * tpRho d b j)

/-- The input of `tpJM`: the context and `j − 1` (from `foldRange`); `j = y + 1`. -/
abbrev TJ : Type := TC × ℕ

/-- `j`. -/
def tjJ (z : TJ) : ℕ := z.2 + 1

/-- The data of `psFoldM` for `j`. -/
def tpPSD (z : TJ) (PN : ℕ) (fl : List Bool) : PSD :=
  (tcPad z.1, tcI z.1, tcD z.1, tjJ z, tpRho (tcD z.1) (tcB z.1) (tjJ z), tcPn z.1, PN, fl)

/-- The preferred-packing context of the hash entry `hi` for `j` (small case). -/
def tpPpCtx (z : TJ) (PN hi : ℕ) : PCtx :=
  (tcPad z.1, imgInst (tcI z.1) (psN (tcD z.1) (tjJ z)) (tcPn z.1) hi, tcD z.1, PN)

/-- The body of the sparse case. -/
def famBodyB (c1 cp x0 : ℕ) : Stepped (PSC (Option ℕ) × List ℕ) (Option ℕ) :=
  Stepped.mapIn (fun p : PSC (Option ℕ) × List ℕ => ((psI p.1.1, psJ p.1.1), p.2)) (famEvM c1 cp x0)

/-- The small case: the best image packing over the hash entries (input `(z, PN)`). -/
def tpSmallM : Stepped (TJ × ℕ) (Option ℕ) :=
  Stepped.foldRange (fun q : TJ × ℕ => (tcPn q.1.1 - 1) * tcPn q.1.1)
    (Stepped.bind
      (Stepped.mapIn (fun p : (TJ × ℕ) × ℕ =>
          (tpPpCtx p.1.1 p.1.2 p.2, tjJ p.1.1, rangeP (tcPad p.1.1.1) (psN (tcD p.1.1.1) (tjJ p.1.1))))
        ppM)
      (Stepped.ofFun fun r : ((TJ × ℕ) × ℕ) × Option (List ℕ) =>
        r.2.map (wtL (piWt (tcI r.1.1.1.1)))))
    (fun acc _ o => optMax acc o) (fun _ => none)

/-- The sparse case (input `(z, PN)`): the field, then `psFoldM` with `famEvM`. -/
def tpSparseM (c1 cp x0 : ℕ) : Stepped (TJ × ℕ) (Option ℕ) :=
  Stepped.bind
    (Stepped.mapIn (fun q : TJ × ℕ => (tcPad q.1.1,
      lMu (psN (tcD q.1.1) (tjJ q.1)) (tcD q.1.1 * tpRho (tcD q.1.1) (tcB q.1.1) (tjJ q.1)))) fieldM)
    (Stepped.mapIn (fun q : (TJ × ℕ) × List Bool => (tpPSD q.1.1 q.1.2 q.2, (none : Option ℕ)))
      (psFoldM (famBodyB c1 cp x0) optMax))

/-- **One `j`**: the prime `PN`, then the small or the sparse case. -/
def tpJM (c1 cp x0 : ℕ) : Stepped TJ (Option ℕ) :=
  Stepped.bind (Stepped.mapIn (fun z : TJ => psN (tcD z.1) (tjJ z) + 1) primeFromM)
    (Stepped.branch (fun q : TJ × ℕ =>
        if tpSmall (tcD q.1.1) (tcB q.1.1) (tjJ q.1) then Sum.inl q else Sum.inr q)
      tpSmallM (tpSparseM c1 cp x0))

/-- **The core**: the largest weight over `j = 1, …, min(k, m)`. -/
def tpCoreM (c1 cp x0 : ℕ) : Stepped TC ℕ :=
  Stepped.foldRange (fun z : TC => min (tcK z) (piSets (tcI z)).length) (tpJM c1 cp x0)
    (fun acc _ o => max acc (o.getD 0)) (fun _ => 0)

/-- The pad length for `d` and `m` sets. -/
def tpPadLen (d m : ℕ) : ℕ := psPadLen (psN d m) d m

/-- Pad, the prime `Pn`, the core, on `(k, I)`. -/
def tpMainM (d c1 cp x0 : ℕ) : Stepped (ℕ × PI) ℕ :=
  Stepped.bind (unaryM fun z : ℕ × PI => tpPadLen d (piSets z.2).length)
    (Stepped.bind (Stepped.mapIn (fun q : (ℕ × PI) × List Unit => piN q.1.2 + 1) primeFromM)
      (Stepped.mapIn (fun q : ((ℕ × PI) × List Unit) × ℕ =>
          ((q.1.2, q.1.1.2, d, q.1.1.1, bParL d q.1.1.1, q.2) : TC))
        (tpCoreM c1 cp x0)))

/-- **The machine of `thm:packing` with space, packing part.** -/
def tpTopM (d c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn (tpPackIn d) (tpMainM d c1 cp x0)) natWord

/-- **The machine of `thm:packing` with space, coverage part.** -/
def tpCovTopM (d c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn (tpCovIn d) (tpMainM d c1 cp x0)) natWord

/-- The reachable contexts: sets of at most `d` elements, nonempty, in `[n]` (`PIOK`),
`d ≥ 2`, `b = bParL d k`, a long pad, `Pn` the least prime `> n`. -/
def TCOK (z : TC) : Prop :=
  PIOK (tcI z) (tcD z) ∧ 2 ≤ tcD z ∧ tcB z = bParL (tcD z) (tcK z) ∧
    tpPadLen (tcD z) (piSets (tcI z)).length ≤ (tcPad z).length ∧
    tcPn z = leastPrimeAbove (piN (tcI z))

/-! ## Pure values -/

/-- The data of `j` from the context (pure: `PN` and the field computed by their specifications). -/
def tpPSDv (z : TC) (j : ℕ) : PSD :=
  tpPSD (z, j - 1) (leastPrimeAbove (psN (tcD z) j))
    (fieldOf (lMu (psN (tcD z) j) (tcD z * tpRho (tcD z) (tcB z) j)))

/-- The small case (pure). -/
def tpSmallVal (z : TC) (j : ℕ) : Option ℕ :=
  ((List.range ((tcPn z - 1) * tcPn z)).map fun hi =>
    (ppVal (tpPpCtx (z, j - 1) (leastPrimeAbove (psN (tcD z) j)) hi) j
      (rangeP (tcPad z) (psN (tcD z) j))).map (wtL (piWt (tcI z)))).foldl optMax none

/-- The sparse case (pure). -/
def tpSparseVal (z : TC) (j : ℕ) : Option ℕ :=
  (psList (tpPSDv z j)).foldl (fun acc F => optMax acc (famVal (tcI z) j F)) none

/-- The answer for `j` (pure). -/
def tpJVal (z : TC) (j : ℕ) : Option ℕ :=
  if tpSmall (tcD z) (tcB z) j then tpSmallVal z j else tpSparseVal z j

/-- The answer (pure): the largest `tpJVal` over `j = 1, …, min(k, m)`, or `0`. -/
def tpVal (z : TC) : ℕ :=
  (List.range (min (tcK z) (piSets (tcI z)).length)).foldl (fun acc y => max acc ((tpJVal z (y + 1)).getD 0)) 0

/-- The context of the input `(k, I)` (pure), for `d`. -/
def tcOf (d : ℕ) (x : ℕ × PI) : TC :=
  (List.replicate (tpPadLen d (piSets x.2).length) (), x.2, d, x.1, bParL d x.1, leastPrimeAbove (piN x.2))

end RingCSP.Sparse2
