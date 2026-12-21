module

public import RingCSP.HS.Defs
public import RingCSP.Cont.TMDefs
public import RingCSP.Cont.IODefs
public import StepMachines.Prog.Comb
public import StepMachines.Prog.Range

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

/-! ## Instances -/

/-- The instance tuple `(r, n, arcs)`. -/
abbrev HI : Type := ℕ × ℕ × List (ℕ × ℕ × ℤ)

/-- The tuple of `G` with parameter `r`. -/
def hsI (G : ZDigraph) (r : ℕ) : HI := (r, G.n, G.arcs)

/-- The number of arcs. -/
def hM (I : HI) : ℕ := I.2.2.length

/-- The clamped parameter `min r m`. -/
def hRc (I : HI) : ℕ := min I.1 (hM I)

/-- Tail, head, cost of arc `j` (as `ZDigraph.tl`, `hd`, `cst`). -/
def tlI (I : HI) (j : ℕ) : ℕ := (I.2.2.getD j (0, 0, 0)).1
def hdI (I : HI) (j : ℕ) : ℕ := (I.2.2.getD j (0, 0, 0)).2.1
def cstI (I : HI) (j : ℕ) : ℤ := (I.2.2.getD j (0, 0, 0)).2.2

theorem tlI_hsI (G : ZDigraph) (r j : ℕ) : tlI (hsI G r) j = G.tl j := rfl
theorem hdI_hsI (G : ZDigraph) (r j : ℕ) : hdI (hsI G r) j = G.hd j := rfl
theorem cstI_hsI (G : ZDigraph) (r j : ℕ) : cstI (hsI G r) j = G.cst j := rfl
theorem hM_hsI (G : ZDigraph) (r : ℕ) : hM (hsI G r) = G.m := rfl

/-! ## Decoding -/

/-- The inverse of `zcode`. -/
def zdec (k : ℕ) : ℤ := if k % 2 = 0 then ((k / 2 : ℕ) : ℤ) else -(((k + 1) / 2 : ℕ) : ℤ)

/-- The input word as `(instance, i)`: the numbers are `r :: i :: n :: m :: arcs`, and
`i :: n :: m :: arcs` is laid out as `Digraph.nats` of `RingCSPSpecCont` (`parseDig`). -/
def hsDec (w : List Bool) : HI × ℕ :=
  let L := RingCSP.Group3.decNats w
  let t := RingCSP.Cont.parseDig (L.drop 1)
  ((L.headD 0, t.2.1, t.2.2.map fun a => (a.1, a.2.1, zdec a.2.2)), t.1)

/-- The first `k` base-`b` digits of `t`, least significant first. -/
def digs (b k t : ℕ) : List ℕ := (List.range k).map fun p => t / b ^ p % b

/-- The list is strictly increasing. -/
def incrB (l : List ℕ) : Bool := (l.zip l.tail).all fun p => decide (p.1 < p.2)

/-- The set `Z` with index `i` (as a strictly increasing list), if there is one: the base-`n²`
digits of `i` are the elements of `Z` followed by at least one padding digit `n² − 1`
(`ZDigraph.encZ`). -/
def decZ (I : HI) (i : ℕ) : Option (List ℕ) :=
  let B := I.2.1 * I.2.1
  let ds := digs B (hRc I) i
  let Zl := ds.takeWhile fun d => d != B - 1
  if ((ds.dropWhile fun d => d != B - 1).all fun d => d == B - 1) && incrB Zl &&
      (Zl.all fun d => decide (d < hM I)) && decide (Zl.length < hRc I) &&
      decide (i < B ^ hRc I) then some Zl else none

/-- The shortcut (`n ≤ m`, else no Hamiltonian cycle) and the set `Z` of index `i`. -/
def hsPrep (x : HI × ℕ) : Option (HI × List ℕ) :=
  if x.1.2.1 ≤ hM x.1 then (decZ x.1 x.2).map fun Zl => (x.1, Zl) else none

/-! ## Connector sets, routings, completion, order -/

/-- No repetitions. -/
def nodupB (l : List ℕ) : Bool := decide (l.dedup = l)

/-- `C(m, min r m)`: the number of candidate sets. -/
def mC (I : HI) : ℕ := (hM I).choose (hRc I)

/-- The `c`-th `r`-set of arcs (strictly decreasing list of arc indices). -/
def candN (I : HI) (c : ℕ) : List ℕ := RingCSP.Cont.unrankSub (hM I) (hRc I) c

/-- Pairwise distinct tails and pairwise distinct heads. -/
def connB (I : HI) (N : List ℕ) : Bool := nodupB (N.map (tlI I)) && nodupB (N.map (hdI I))

/-- `N` is a connector list containing `Z`. -/
def candOK (I : HI) (Z N : List ℕ) : Bool := connB I N && Z.all fun z => N.contains z

/-- The `j`-th routing candidate of `N` as an association list `(y, ρ y)`. -/
def rhoL (I : HI) (N : List ℕ) (j : ℕ) : List (ℕ × ℕ) :=
  (N.map (hdI I)).zip (RingCSP.Cont.TM.permUnrank N.length (N.map (tlI I)) j)

/-- The routing of an association list (identity off its keys). -/
def rhoF (ρL : List (ℕ × ℕ)) (y : ℕ) : ℕ := ((ρL.find? fun p => p.1 == y).map Prod.snd).getD y

/-- The candidate fixes every head that is also a tail. -/
def routeOK (I : HI) (N : List ℕ) (ρL : List (ℕ × ℕ)) : Bool :=
  ρL.all fun p => !((N.map (tlI I)).contains p.1) || p.2 == p.1

/-- The head of the arc of `N` leaving `x` (`0` if none; `ZDigraph.headOf`). -/
def headOfL (I : HI) (N : List ℕ) (x : ℕ) : ℕ :=
  ((N.find? fun j => tlI I j == x).map (hdI I)).getD 0

/-- One step of `σ = ρ ∘ headOf`. -/
def sigmaL (I : HI) (N : List ℕ) (ρL : List (ℕ × ℕ)) (x : ℕ) : ℕ := rhoF ρL (headOfL I N x)

/-- `σ^[k] x`. -/
def iterL (I : HI) (N : List ℕ) (ρL : List (ℕ × ℕ)) (k x : ℕ) : ℕ :=
  (List.replicate k ()).foldr (fun _ v => sigmaL I N ρL v) x

/-- `N` completes the routing: every tail reaches every tail in fewer than `|N|` steps. -/
def complB (I : HI) (N : List ℕ) (ρL : List (ℕ × ℕ)) : Bool :=
  (N.map (tlI I)).all fun x => (N.map (tlI I)).all fun x' =>
    (List.range N.length).any fun k => iterL I N ρL k x == x'

/-- Sum of the positive parts of the costs. -/
def posC (I : HI) (N : List ℕ) : ℕ := (N.map fun j => (cstI I j).toNat).sum

/-- Sum of the negative parts of the costs. -/
def negC (I : HI) (N : List ℕ) : ℕ := (N.map fun j => (-cstI I j).toNat).sum

/-- The heads listed in increasing order of the tails (`ZDigraph.headList`). -/
def headListL (I : HI) (N : List ℕ) : List ℕ :=
  ((N.map (tlI I)).insertionSort (· ≤ ·)).map (headOfL I N)

/-- `a < b` lexicographically at the first difference (for lists of equal length). -/
def lexLtB (a b : List ℕ) : Bool :=
  (((a.zip b).find? fun p => p.1 != p.2).map fun p => decide (p.1 < p.2)).getD false

/-- `N'` precedes `N` (`ZDigraph.Prec`). -/
def precB (I : HI) (N' N : List ℕ) : Bool :=
  decide (posC I N' + negC I N < posC I N + negC I N') ||
    (decide (posC I N' + negC I N = posC I N + negC I N') &&
      lexLtB (headListL I N') (headListL I N))

/-- Every element of `a` is in `b`. -/
def subB (a b : List ℕ) : Bool := a.all fun x => b.contains x

/-- Same tails and same heads (as sets). -/
def sameB (I : HI) (N' N : List ℕ) : Bool :=
  subB (N'.map (tlI I)) (N.map (tlI I)) && subB (N.map (tlI I)) (N'.map (tlI I)) &&
    subB (N'.map (hdI I)) (N.map (hdI I)) && subB (N.map (hdI I)) (N'.map (hdI I))

/-- `N'` is an earlier connector list for the ends of `N` that completes `ρ`. -/
def badB (I : HI) (N : List ℕ) (ρL : List (ℕ × ℕ)) (N' : List ℕ) : Bool :=
  connB I N' && sameB I N' N && precB I N' N && complB I N' ρL

/-! ## Reference functions (the values of the loops) -/

/-- Some earlier connector set completes `ρ` (loop `badM`). -/
def anyBad (I : HI) (N : List ℕ) (ρL : List (ℕ × ℕ)) : Bool :=
  (List.range (mC I)).any fun c => badB I N ρL (candN I c)

/-- The routing test of the `j`-th candidate (the guard of `inFM`'s body). -/
def rtB (I : HI) (N : List ℕ) (j : ℕ) : Bool :=
  routeOK I N (rhoL I N j) && complB I N (rhoL I N j)

/-- `N ∈ F` (loop `inFM`). -/
def inFB (I : HI) (N : List ℕ) : Bool :=
  (List.range N.length.factorial).any fun j => rtB I N j && !anyBad I N (rhoL I N j)

/-- `|F_{Z}|` for the set of the list `Z` (loop `cntM`). -/
def cntF (I : HI) (Z : List ℕ) : ℕ :=
  (List.range (mC I)).countP fun c => candOK I Z (candN I c) && inFB I (candN I c)

/-- The last step: `none` if `|F_Z| = 0`, else the mask `|F_Z| ≤ d |F_{Z ∪ {j}}|`. -/
def finish (q : ((HI × List ℕ) × ℕ) × List ℕ) : Option (List Bool) :=
  if q.1.2 = 0 then none
  else some (q.2.map fun c' => decide (q.1.2 ≤ alsxD q.1.1.1.2.1 q.1.1.1.1 * c'))

/-- The entry for the instance `I` and the set `Z` (`coreM`). -/
def maskOf (I : HI) (Z : List ℕ) : Option (List Bool) :=
  finish (((I, Z), cntF I Z), (List.range (hM I)).map fun j => cntF I (Z ++ [j]))

/-- The entry for an input word (`hsTopM`, before `entryWord`). -/
def hsRef (w : List Bool) : Option (List Bool) :=
  match hsPrep (hsDec w) with
  | some p => maskOf p.1 p.2
  | none => none

/-! ## Step bounds -/

/-- Steps of `cntM`. -/
def t1B (I : HI) : ℕ := mC I * ((hRc I).factorial * (2 * mC I + 2) + 2)

/-- Steps of `coreM`. -/
def tB (I : HI) : ℕ := (hM I + 2) * (t1B I + 2)

/-! ## The machine -/

/-- Loop over the earlier connector sets `N'` (`c' < C(m, r)`): is there a bad one? -/
def badM : Stepped (HI × List ℕ × List (ℕ × ℕ)) Bool :=
  Stepped.foldRange (fun a : HI × List ℕ × List (ℕ × ℕ) => mC a.1)
    (Stepped.ofFun fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ =>
      badB p.1.1 p.1.2.1 p.1.2.2 (candN p.1.1 p.2))
    (fun acc _ b => acc || b) (fun _ => false)

/-- Loop over the routing candidates `j < |N|!`: `N ∈ F`. -/
def inFM : Stepped (HI × List ℕ) Bool :=
  Stepped.foldRange (fun a : HI × List ℕ => a.2.length.factorial)
    (Stepped.ite (fun p : (HI × List ℕ) × ℕ => rtB p.1.1 p.1.2 p.2)
      (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, p.1.2, rhoL p.1.1 p.1.2 p.2))
        (Stepped.mapOut badM not))
      (Stepped.const false))
    (fun acc _ b => acc || b) (fun _ => false)

/-- Loop over the candidates `N` (`c < C(m, r)`): `|F_{Z'}|`. -/
def cntM : Stepped (HI × List ℕ) ℕ :=
  Stepped.foldRange (fun a : HI × List ℕ => mC a.1)
    (Stepped.ite (fun p : (HI × List ℕ) × ℕ => candOK p.1.1 p.1.2 (candN p.1.1 p.2))
      (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, candN p.1.1 p.2)) inFM)
      (Stepped.const false))
    (fun acc _ b => acc + b.toNat) (fun _ => 0)

/-- Loop over the arcs `j < m`: the counts `|F_{Z ∪ {j}}|`. -/
def cntsM : Stepped (HI × List ℕ) (List ℕ) :=
  Stepped.foldRange (fun a : HI × List ℕ => hM a.1)
    (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, p.1.2 ++ [p.2])) cntM)
    (fun acc _ c => acc ++ [c]) (fun _ => [])

/-- `|F_Z|`, then the counts, then the entry. -/
def coreM : Stepped (HI × List ℕ) (Option (List Bool)) :=
  Stepped.bind cntM
    (Stepped.bind (Stepped.mapIn (fun q : (HI × List ℕ) × ℕ => q.1) cntsM) (Stepped.ofFun finish))

/-- The selector of the top machine. -/
def hsSel (o : Option (HI × List ℕ)) : (HI × List ℕ) ⊕ Unit :=
  match o with
  | some p => .inl p
  | none => .inr ()

/-- The machine: decode, shortcut or core, write the entry. -/
def hsTopM : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut
    (Stepped.mapIn (fun w => hsPrep (hsDec w))
      (Stepped.branch hsSel coreM (Stepped.const (none : Option (List Bool)))))
    entryWord

end RingCSP.HSM
