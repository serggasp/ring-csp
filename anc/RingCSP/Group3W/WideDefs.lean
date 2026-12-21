module

public import RingCSP.Group3W.WMachDefs

@[expose] public section

namespace RingCSP.Group3W

open Groundwork Groundwork.Sparsify CountKSat RingCSPSpecGroup3 RingCSPSpecUniform RingCSP.Front RingCSP.Alg
  RingCSP.Main

/-! ### Clauses under fixed literals -/

/-- The literal `l` is on a variable fixed by `U`. -/
def litFixed (U : List (ℕ × Bool)) (l : ℕ × Bool) : Bool := (List.lookup l.1 U).isSome

/-- The literal `l` is true under `U`. -/
def litTrue (U : List (ℕ × Bool)) (l : ℕ × Bool) : Bool := List.lookup l.1 U == some l.2

/-- The clause `cl` simplified by `U`: `none` if satisfied under `U` or tautological, otherwise
its literals on unfixed variables, deduplicated. -/
def simpCl (U : List (ℕ × Bool)) (cl : List (ℕ × Bool)) : Option (List (ℕ × Bool)) :=
  bif cl.any (litTrue U) || cl.any (fun l => cl.contains (l.1, !l.2)) then none
  else some ((cl.filter fun l => !litFixed U l).dedup)

/-- The literals of `P`, negated. -/
def negL (P : List (ℕ × Bool)) : List (ℕ × Bool) := P.map fun l => (l.1, !l.2)

/-! ### The outer walk on nodes `(long, short, U)` -/

/-- An outer node: long clauses, short clauses, fixed literals. -/
abbrev ONd : Type := RCNF × RCNF × List (ℕ × Bool)

/-- The long clauses simplified by the fixed literals; satisfied ones dropped, those of width
`≤ k'` moved to the short clauses. -/
def oSettle (k' : ℕ) (y : ONd) : ONd :=
  ((y.1.filterMap (simpCl y.2.2)).filter (fun c => decide (k' < c.length)),
    y.2.1 ++ (y.1.filterMap (simpCl y.2.2)).filter (fun c => decide (c.length ≤ k')), y.2.2)

/-- One outer step on the first long clause `x`: **A** its prefix of `k'` literals as a short
clause; **B** the prefix fixed false, the rest of `x` kept (then settled). -/
def oStepN (k' : ℕ) (y : ONd) : Option (ONd × ONd) :=
  bif y.1.isEmpty then none
  else some ((y.1.tail, (y.1.headD []).take k' :: y.2.1, y.2.2),
    oSettle k' ((y.1.headD []).drop k' :: y.1.tail, y.2.1,
      y.2.2 ++ negL ((y.1.headD []).take k')))

/-- The formula of an outer node: the fixed literals as unit clauses, then the short clauses. -/
def oLeafF (y : ONd) : RCNF := y.2.2.map (fun l => [l]) ++ y.2.1

/-- The budget invariant of the outer walk (`G` of `Groundwork.Sparsify.length_leaves_le`): `t`
literals fixed, on distinct variables `< n`; the long clauses are simplified (width `> k'`,
distinct variables, none fixed); the short ones have width `≤ k'`; every clause is a sublist of
a clause of `F`, at most `|F|` of them; `p` steps taken within the budget `m + t / k'`. -/
def OInv (k' n : ℕ) (F : RCNF) (m : ℕ) (y : ONd) (p t : ℕ) : Prop :=
  y.2.2.length = t ∧ (y.2.2.map Prod.fst).Nodup ∧ (∀ l ∈ y.2.2, l.1 < n) ∧
    (∀ c ∈ y.1, k' < c.length ∧ (c.map Prod.fst).Nodup ∧ ∀ l ∈ c, List.lookup l.1 y.2.2 = none) ∧
    (∀ c ∈ y.2.1, c.length ≤ k') ∧
    (∀ c ∈ y.1 ++ y.2.1, ∃ cl ∈ F, c.Sublist cl) ∧
    y.1.length + y.2.1.length ≤ F.length ∧
    y.1.length + p ≤ m + t / k'

/-! ### The machine -/

/-- The data carried by the outer walk: `n + 1` in unary, the constraint items and the modulus. -/
abbrev OX : Type := List Unit × WX

/-- The input of the outer walk: the clauses and the data. -/
abbrev OIn : Type := RCNF × OX

/-- A node of the outer walk. -/
abbrev ODn : Type := ONd × OX

/-- The outer step, the data unchanged. -/
def oStep (k' : ℕ) (y : ODn) : Option (ODn × ODn) :=
  (oStepN k' y.1).map fun lh => ((lh.1, y.2), (lh.2, y.2))

/-- The root of the outer walk: the clauses settled with no fixed literal. -/
def oRoot (k' : ℕ) (p : OIn) : ODn := (oSettle k' (p.1, [], []), p.2)

/-- The input of the inner weighted walk at an outer leaf
(`= (spIn s (n + 1) (oLeafF y.1), (Ct, M))`). -/
def oLeafIn (s : ℕ) (y : ODn) : WIn := (((PaddedDescent.tauOf s, y.2.1), oLeafF y.1), y.2.2)

/-- The outer leaf machine: `0` if the leaf formula has an empty clause, else the weighted walk. -/
def oLeafT (k' s : ℕ) : Stepped ODn ℕ :=
  Stepped.ite (fun y => (oLeafF y.1).any List.isEmpty) (Stepped.const 0)
    (Stepped.mapIn (oLeafIn s) (wWalk k'))

/-- The outer summing walk. -/
def oWalk (k' s : ℕ) : Stepped OIn ℕ := walkSum (oStep k') (oRoot k') (oLeafT k' s)

/-- The final map: the signed residue modulo `M`. -/
def oFin (p : OIn × ℕ) : ℤ := liftZ p.1.2.2.2 p.2

/-- The counting machine on the walk input. -/
def oCount (k' s : ℕ) : Stepped OIn ℤ := Stepped.bind (oWalk k' s) (Stepped.ofFun oFin)

/-- The walk input of the word `w`, read off `wInOf 0 w` (`= (spIn 0 (n + 1) F, (Ct, M))`). -/
def wdInOf (w : List Bool) : OIn := ((wInOf 0 w).1.2, ((wInOf 0 w).1.1.2, (wInOf 0 w).2))

/-- The machine for `cor:wide` (inner width `k'`, precision `s`). -/
def wdM (k' s : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn wdInOf (oCount k' s)) intWord

/-! ### Measures -/

/-- The outer leaves, cut at the depth budget `m + n / k'`. -/
def oLeaves (k' n : ℕ) (F : RCNF) : List ONd :=
  leaves (oStepN k') ((F.filter fun cl => decide (k' < cl.length)).length + n / k')
    (oSettle k' (F, [], []))

/-- The value of the outer leaf machine at the node `y`. -/
def oLeafV (k' s : ℕ) (y : ODn) : ℕ :=
  if (oLeafF y.1).any List.isEmpty then 0
  else ((spLeaves k' s y.2.1.length (oLeafF y.1)).map fun z =>
    ((cgZ (wLeafH k' (leafG z) y.2.2.1) : ZMod y.2.2.2).val)).sum

/-- The largest time of the outer leaf machine over the outer leaves. -/
def tLeafO (k' s n : ℕ) (F Ct : RCNF) : ℕ :=
  ((oLeaves k' n F).map fun y =>
    if (oLeafF y).any List.isEmpty then 1 else walkTW k' s (n + 1) (oLeafF y) Ct).foldr max 0

/-- The number of steps of the outer walk. -/
def walkTO (k' s n : ℕ) (F Ct : RCNF) : ℕ := (oLeaves k' n F).length * (tLeafO k' s n F Ct + 2)

end RingCSP.Group3W
