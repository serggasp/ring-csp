module

public import RingCSP.Cont.TDefs
public import RingCSP.Cont.SCMDefs

@[expose] public section

namespace RingCSP.Cont.TM

open Finset RingCSPSpecCont RingCSPSpecUniform RingCSP.Cont Groundwork

/-! ## Context and pad -/

/-- The context: the decoded digraph and the unary pad. -/
abbrev TC : Type := DigT × List Unit

/-- The pad length `(2n + 2)(W + 1)`. -/
def tPadLen (t : DigT) : ℕ := (2 * t.1 + 2) * (t.2.1 + 1)

/-- Grow the pad, one cell per step. -/
def tPadLoop : Stepped DigT (List Unit) :=
  Stepped.foldRange tPadLen (Stepped.ofFun fun _ : DigT × ℕ => ()) (fun acc _ _ => () :: acc)
    (fun _ => [])

/-- A digraph as a tuple. -/
def ofDig (G : Digraph) : DigT := (G.n, G.W, G.arcs)

/-! ## The counting machine -/

/-- The bounds of the loop of `P`: `|outIdx v| − 1` for the high-degree vertices, then `n` for
the `δ z²` guess entries. -/
def cBounds (P : Digraph) : List ℕ :=
  (highV P).map (fun v => (outIdx P v).length - 1) ++
    List.replicate (tDelta P.n * tZ P.n * tZ P.n) P.n

/-- The branch chosen by `c`: the arcs of the low-degree vertices and the `c_j`-th out-arc of the
`j`-th high-degree vertex. -/
def branchSet (P : Digraph) (c : List ℕ) : Finset ℕ :=
  ((range P.arcs.length).filter fun i => (arcAt P i).1 ∉ highV P) ∪
    ((highV P).zip c).toFinset.image fun p => (outIdx P p.1).getD p.2 0

/-- The engine instance with the degree bound cut from the pad. -/
def tBCspP (P : Digraph) (pad : List Unit) (r : List ℕ) : BCsp :=
  (P.nats ++ r, List.replicate (tNv P r) 2, (List.range (tZ P.n)).map (tScope P r),
    pad.take (P.n * P.W))

/-- The engine's evaluator, guarded: `none` unless `n ≤ |arcs|` (then `tEvE`). The guard makes
it polynomial in the data (`n` is binary; with it, `n` is bounded by the length of the data);
the machine runs the engine only on instances with `n ≤ |arcs|`, where `tEvG = tEvE`. -/
def tEvG (dat : List ℕ) (k : ℕ) (vals : List ℕ) : Option ℕ :=
  if (toDig (parseDigRest dat).1).n ≤ (toDig (parseDigRest dat).1).arcs.length then
    tEvE dat k vals
  else none

/-- The state of the loop: the padded digraph (tuple), the pad, the current list `c ++ r`. -/
abbrev CSt : Type := TC × List ℕ

/-- The guard of a context: `n ≤ |pad|` (true on real runs, where `|pad| = (2n+2)(W+1)`, also for
the padded digraph, `padN n ≤ 2n`). Every step that computes something of size `n` is guarded. -/
def nOK (x : TC) : Bool := decide ((toDig x.1).n ≤ x.2.length)

/-- The loop bounds of a context, guarded. -/
def cBoundsS (x : TC) : List ℕ := if nOK x then cBounds (toDig x.1) else []

/-- The branch digraph of a state (guarded). -/
def cGraph (s : CSt) : Digraph :=
  if nOK s.1 then
    restrictG (toDig s.1.1) (branchSet (toDig s.1.1) (s.2.take (highV (toDig s.1.1)).length))
  else ⟨0, 0, []⟩

/-- The guess of a state (guarded). -/
def cGuess (s : CSt) : List ℕ :=
  if nOK s.1 then s.2.drop (highV (toDig s.1.1)).length else []

/-- The engine runs on a state: guard, `n ≤ |arcs|` of the branch digraph (otherwise the branch
has no Hamiltonian cycle), and the guess conditions. -/
def cOK (s : CSt) : Bool :=
  if nOK s.1 then
    decide ((cGraph s).n ≤ (cGraph s).arcs.length ∧
      GuessOK (toDig s.1.1).n (tDelta (toDig s.1.1).n) (tZ (toDig s.1.1).n) (cGuess s))
  else false

/-- The engine instance of a state (the empty instance if `cOK` fails). -/
def cInst (s : CSt) : BCsp :=
  if cOK s then tBCspP (cGraph s) s.1.2 (cGuess s) else ([], [], [], [])

/-- The start of the loop: pad the digraph, all entries 0 (no iteration if the guard fails). -/
def cStart (x : TC) : Option CSt :=
  if nOK x then
    some ((ofDig (padG (toDig x.1)), x.2), (cBoundsS (ofDig (padG (toDig x.1)), x.2)).map fun _ => 0)
  else none

/-- The next list. -/
def cNext (s : CSt) : Option CSt := (SC.nextBL (cBoundsS s.1) s.2).map fun v => (s.1, v)

/-- The zero vector of length `n' W + 1` (`n' = padN n`), cut from the pad. -/
def cZero (x : TC) : List ℕ := (x.2.take (padN x.1.1 * x.1.2.1 + 1)).map fun _ => 0

/-- The counting core: the sum over branches and guesses of the engine's outputs. -/
def countCoreM (c1 cp x0 : ℕ) : Stepped TC (List ℕ) :=
  Stepped.foldWhile cStart cNext
    (Stepped.branch (fun s : CSt => if cOK s then Sum.inl s else Sum.inr s)
      (Stepped.mapIn cInst (engM c1 cp x0 tEvG))
      (Stepped.ofFun fun _ : CSt => ([] : List ℕ)))
    (fun acc _ v => vecAdd acc v) cZero

/-- The counts of weight `0, …, n W` (`tspCountL`). -/
def countM (c1 cp x0 : ℕ) : Stepped TC (List ℕ) :=
  Stepped.bind (countCoreM c1 cp x0)
    (Stepped.ofFun fun p : TC × List ℕ => p.2.take (p.1.1.1 * p.1.1.2.1 + 1))

/-- The machine of `thm:tsp`, second statement: decode, pad, count, write. -/
def countTopM (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn decDig (Stepped.bind tPadLoop (countM c1 cp x0))) encNats

/-! ## The membership machine (draft H10) -/

/-- The next arc of `S` after arc `i` (the arc of `S` leaving the head of `i`). -/
def nextArc (G : Digraph) (S : Finset ℕ) (i : ℕ) : Option ℕ :=
  (sortL S).find? fun j => (arcAt G j).1 = (arcAt G i).2

/-- A polynomial linkage test: arcs of `G`, degrees `≤ 1`, every walk along `S` stops within
`|S|` arcs. -/
def isLinkB (G : Digraph) (S : Finset ℕ) : Bool :=
  decide (S ⊆ range G.arcs.length ∧
    (∀ i ∈ S, ∀ j ∈ S, (arcAt G i).1 = (arcAt G j).1 → i = j) ∧
    (∀ i ∈ S, ∀ j ∈ S, (arcAt G i).2 = (arcAt G j).2 → i = j) ∧
    ∀ i ∈ S, (fun o : Option ℕ => o.bind (nextArc G S))^[S.card] (some i) = none)

/-- The `j`-th permutation of `L` (factorial number system; `k = |L|`). -/
def permUnrank : ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, L, j => L.getD (j / k.factorial) 0 :: permUnrank k (L.eraseIdx (j / k.factorial))
      (j % k.factorial)

/-- The `j`-th matching of `S`: the sorted `Y` zipped with the `j`-th permutation of the
sorted `X`. -/
def pmAt (G : Digraph) (S : Finset ℕ) (j : ℕ) : Finset (ℕ × ℕ) :=
  ((sortL (lkY G S)).zip (permUnrank (lkX G S).card (sortL (lkX G S)) j)).toFinset

/-- The class of `S` with its `j`-th matching. -/
def hClassAt (G : Digraph) (S : Finset ℕ) (j : ℕ) : HClass :=
  (lkX G S, lkI G S, lkY G S, pmAt G S j)

/-- A polynomial eligibility test (`LinkElig` with `isLinkB`). -/
def eligB (G : Digraph) (k : HClass) (S : Finset ℕ) : Bool :=
  isLinkB G S && decide (lkX G S = k.1 ∧ lkI G S = k.2.1 ∧ lkY G S = k.2.2.1 ∧
    IsPM k.1 k.2.2.1 k.2.2.2 ∧ Compat G S k.2.2.2)

/-- The `c`-th set of `s` arcs. -/
def arcSetAt (G : Digraph) (s c : ℕ) : Finset ℕ := (unrankSub G.arcs.length s c).toFinset

/-- The inner test: the `c`-th set of `|S|` arcs is not an eligible lighter set. -/
def innerOK (G : Digraph) (S : Finset ℕ) (j c : ℕ) : Bool :=
  !(eligB G (hClassAt G S j) (arcSetAt G S.card c) &&
    decide (setWt (hWt G) (arcSetAt G S.card c) < setWt (hWt G) S))

/-- The pure form of the membership machine. -/
def memHB (G : Digraph) (S : Finset ℕ) : Bool :=
  decide (S = ∅) || (isLinkB G S && (List.range (lkX G S).card.factorial).any fun j =>
    eligB G (hClassAt G S j) S &&
      (List.range (G.arcs.length.choose S.card)).all fun c => innerOK G S j c)

/-- The input of the membership machine. -/
abbrev MQ : Type := TC × List ℕ

/-- The graph and the set of a query. -/
def mG (q : MQ) : Digraph := toDig q.1.1

/-- The set of a query. -/
def mS (q : MQ) : Finset ℕ := q.2.toFinset

/-- The test of the `j`-th matching (inner loop over the codes). -/
def mMatchM : Stepped (MQ × ℕ) Bool :=
  Stepped.foldRange (fun p : MQ × ℕ => (mG p.1).arcs.length.choose (mS p.1).card)
    (Stepped.ofFun fun p : (MQ × ℕ) × ℕ => innerOK (mG p.1.1) (mS p.1.1) p.1.2 p.2)
    (fun acc _ b => acc && b)
    (fun p : MQ × ℕ => eligB (mG p.1) (hClassAt (mG p.1) (mS p.1) p.2) (mS p.1))

/-- The membership machine. -/
def memHM : Stepped MQ Bool :=
  Stepped.branch
    (fun q : MQ => if mS q = ∅ ∨ isLinkB (mG q) (mS q) = false then Sum.inl q else Sum.inr q)
    (Stepped.ofFun fun q : MQ => decide (mS q = ∅))
    (Stepped.foldRange (fun q : MQ => (lkX (mG q) (mS q)).card.factorial) mMatchM
      (fun acc _ b => acc || b) (fun _ => false))

/-! ## The minimisation machine -/

/-- The context of the count on the restriction to `insert i K`. -/
def restrictCtx (p : MQ × ℕ) : TC :=
  (ofDig (restrictG (toDig p.1.1.1) (insert p.2 p.1.2.toFinset)), p.1.1.2)

/-- The body on a container `K`: for every arc `i`, the least weight with a nonzero count on
`insert i K`; `optMin`. -/
def bodyM (c1 cp x0 : ℕ) : Stepped MQ (Option ℕ) :=
  Stepped.foldRange (fun q : MQ => (mG q).arcs.length)
    (Stepped.mapIn restrictCtx (Stepped.mapOut (countM c1 cp x0) firstNZ))
    (fun acc _ v => optMin acc v) (fun _ => none)

/-- The container parameters `(m, ℓ, d)`. -/
def tKPar (t : DigT) : ℕ × ℕ × ℕ := (t.2.2.length, hEll t.1, hD t.1)

/-- The minimisation core: containers with `memHM`, `bodyM` on each, `optMin`. -/
def minCoreM (c1 cp x0 : ℕ) : Stepped TC (Option ℕ) :=
  Stepped.mapIn (fun x : TC => (x, tKPar x.1))
    (contFoldM memHM (bodyM c1 cp x0) (fun acc _ v => optMin acc v) (fun _ => none))

/-- The machine of `thm:tsp`, first statement: decode, pad, minimise, write `optWord`. -/
def minTopM (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn decDig (Stepped.bind tPadLoop (minCoreM c1 cp x0))) optWord

/-! ## The measures of the runs -/

/-- The measure of the counting core on a prepared digraph `P`: the sum over the branches and
over `allLists` of the engine measure (1 when the engine does not run). -/
noncomputable def tCountLam (c : ℝ) (P : Digraph) : ℕ :=
  ((tBranches P).map fun A =>
    ((allLists (tDelta P.n * tZ P.n * tZ P.n) P.n).map fun r =>
      if P.n ≤ (restrictG P A).arcs.length ∧ GuessOK P.n (tDelta P.n) (tZ P.n) r then
        engLam c tEvE (tBCsp (restrictG P A) r)
      else 1).sum).sum

/-- The measure of the minimisation: the container part (listing, with the oracle time
`(m + 2)^{2ℓ + 2}`) plus the counts on all completed containers. -/
noncomputable def tMinLam (c : ℝ) (G : Digraph) : ℕ :=
  ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + hEll G.n + hD G.n + 2) * (G.arcs.length + 2) ^ (2 * hEll G.n + 2) +
    ((contsSpec G.arcs.length (hEll G.n) (hD G.n) (memH G)).map fun K =>
      ((List.range G.arcs.length).map fun i =>
        tCountLam c (padG (restrictG G (insert i K)))).sum).sum

end RingCSP.Cont.TM
