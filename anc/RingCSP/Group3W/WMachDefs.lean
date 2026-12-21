module

public import RingCSP.Group3W.WTreeDefs

@[expose] public section

namespace RingCSP.Group3W

open Groundwork Groundwork.Sparsify CountKSat UniformInK RingCSPSpecGroup3 RingCSPSpecUniform RingCSP.Front
  RingCSP.Alg RingCSP.Main

/-! ### The walk -/

/-- The data carried by the walk: the constraint items and the modulus. -/
abbrev WX : Type := RCNF × ℕ

/-- The input of the weighted walk. -/
abbrev WIn : Type := SIn × WX

/-- A node of the weighted walk. -/
abbrev WNd : Type := SNode × WX

/-- One step: Part B's step, the data unchanged. -/
def wStep (k : ℕ) (y : WNd) : Option (WNd × WNd) :=
  (spStep k y.1).map fun lh => ((lh.1, y.2), (lh.2, y.2))

/-- The root of the weighted walk. -/
def wRoot (p : WIn) : WNd := (spRoot p.1, p.2)

/-- The input of the weighted leaf machine at a leaf. -/
def wLeafIn (k : ℕ) (y : WNd) : ℕ × RCNF := (y.2.2, wLeafH k (leafG y.1) y.2.1)

/-- The leaf sub-machine. -/
def wLeafT (k : ℕ) : Stepped WNd ℕ := Stepped.mapIn (wLeafIn k) wLeafM

/-- The weighted summing walk. -/
def wWalk (k : ℕ) : Stepped WIn ℕ := walkSum (wStep k) wRoot (wLeafT k)

/-- The signed residue of `v` modulo `M`: `r` if `2 r < M`, else `r - M`, for `r = v % M`. -/
def liftZ (M v : ℕ) : ℤ := if 2 * (v % M) < M then ((v % M : ℕ) : ℤ) else ((v % M : ℕ) : ℤ) - M

/-- The final map of the counting part. -/
def wFin (p : WIn × ℕ) : ℤ := liftZ p.1.2.2 p.2

/-- The weighted counting machine on the walk input. -/
def wCount (k : ℕ) : Stepped WIn ℤ := Stepped.bind (wWalk k) (Stepped.ofFun wFin)

/-! ### Parsing -/

/-- A constraint: `(scope, table)`. -/
abbrev WCon : Type := List ℕ × List ℤ

/-- An instance as a tuple `(n, clauses, constraints)`. -/
abbrev WT : Type := ℕ × RCNF × List WCon

/-- The tuple of an instance. -/
def toWT (I : WInst) : WT := (I.n, I.F, I.C.map fun c => (c.scope, c.table))

/-- A literal from its number `2x + [b]`. -/
def litOf (m : ℕ) : ℕ × Bool := (m / 2, m % 2 == 1)

/-- One clause from the front of `r`, and the rest. -/
def parseCl (r : List ℕ) : List (ℕ × Bool) × List ℕ :=
  (((r.drop 1).take (r.headD 0)).map litOf, (r.drop 1).drop (r.headD 0))

/-- One constraint from the front of `r`, and the rest (`2 · 2^ℓ` numbers of table, the exponent
cut at the length of the rest). -/
def parseWCon (r : List ℕ) : WCon × List ℕ :=
  let ℓ := r.headD 0
  let r1 := r.drop 1
  let r2 := r1.drop ℓ
  let e := 2 ^ min ℓ r2.length
  ((r1.take ℓ, pairsZ (r2.take (2 * e))), r2.drop (2 * e))

/-- `m` items from the front of `r` with the one-item parser `p` (at most `|r|` rounds). -/
def loopP {α : Type} (p : List ℕ → α × List ℕ) (m : ℕ) (r : List ℕ) : List α × List ℕ :=
  (List.replicate (min m r.length) ()).foldl
    (fun (st : List α × List ℕ) (_ : Unit) => (st.1 ++ [(p st.2).1], (p st.2).2)) ([], r)

/-- The parser of `I.nats`. -/
def parseW (l : List ℕ) : WT :=
  let n := (l.takeWhile (· == 1)).length
  let r := l.drop (n + 1)
  let pF := loopP parseCl (r.headD 0) (r.drop 1)
  (n, pF.1, (loopP parseWCon (pF.2.headD 0) (pF.2.drop 1)).1)

/-! ### Preprocessing -/

/-- The product of the constants (the constraints with empty scope). -/
def kapOf (C : List WCon) : ℤ := ((C.filter fun c => c.1.isEmpty).map fun c => c.2.getD 0 0).prod

/-- The constraint items on `n + 1` variables (see the header). -/
def ctOf (n : ℕ) (C : List WCon) : RCNF :=
  ((C.filter fun c => !c.1.isEmpty).map fun c => wEnc c.1 c.2) ++
    (List.range n).map (fun x => wEnc [x] [1, 1]) ++ [wEnc [n] [kapOf C, 0]]

/-- The walk input of the word `w`: the clauses on `n + 1` variables, the constraint items, and
the modulus `2^{2|w| + 2}` (more than `2 |Z|`, unit W-21). -/
def wInOf (s : ℕ) (w : List Bool) : WIn :=
  (spIn s ((parseW (RingCSP.Group3.decNats w)).1 + 1) (parseW (RingCSP.Group3.decNats w)).2.1,
    (ctOf (parseW (RingCSP.Group3.decNats w)).1 (parseW (RingCSP.Group3.decNats w)).2.2,
      2 ^ (2 * w.length + 2)))

/-- The selector: `0` if some clause is empty, otherwise the walk input. -/
def wSel (s : ℕ) (w : List Bool) : ℤ ⊕ WIn :=
  bif (parseW (RingCSP.Group3.decNats w)).2.1.any List.isEmpty then .inl 0 else .inr (wInOf s w)

/-- The machine for `cor:weighted` (clause width `≤ k`, precision `s`). -/
def wM (k s : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.branch (wSel s) (Stepped.ofFun id) (wCount k)) intWord

/-! ### Measures -/

/-- The largest leaf measure `2 · tsz (leafRoot (wLeafH k (leafG y) Ct))` over the leaves. -/
def tLeafW (k s n : ℕ) (ψ Ct : RCNF) : ℕ :=
  ((spLeaves k s n ψ).map fun y => 2 * tsz (leafRoot (wLeafH k (leafG y) Ct))).foldr max 0

/-- The number of steps of the weighted walk. -/
def walkTW (k s n : ℕ) (ψ Ct : RCNF) : ℕ := (spLeaves k s n ψ).length * (tLeafW k s n ψ Ct + 2)

end RingCSP.Group3W
