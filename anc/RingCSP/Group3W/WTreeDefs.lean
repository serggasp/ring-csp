module

public import RingCSP.Group3.G3Defs
public import RingCSP.Alg.SizeDefs

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSPSpecGroup3 RingCSPSpecUniform RingCSP.Front RingCSP.Alg RingCSP.Main

/-! ### Tables in items -/

/-- The numbers of a table: per entry its sign (`1` for negative) and its absolute value. -/
def tabNats (t : List ℤ) : List ℕ := t.flatMap fun z => [if z < 0 then 1 else 0, z.natAbs]

/-- The integer with sign number `s` (`1`: negative) and absolute value `a`. -/
def zOf (s a : ℕ) : ℤ := if s = 1 then -(a : ℤ) else (a : ℤ)

/-- A table from its numbers, read in pairs (a trailing odd number is dropped). -/
def pairsZ (l : List ℕ) : List ℤ :=
  (List.range (l.length / 2)).map fun i => zOf (l.getD (2 * i) 0) (l.getD (2 * i + 1) 0)

/-- The item of the scope `s` (nonempty, no repetition) with the table `t`. -/
def wEnc (s : List ℕ) (t : List ℤ) : List (ℕ × Bool) :=
  (encNats (tabNats t)).map (fun b => (s.headD 0, b)) ++ s.map fun x => (x, true)

/-- The scope of an item: its variables, deduplicated (as in `RCNF.scopes`). -/
def itemScope (it : List (ℕ × Bool)) : List ℕ := (it.map Prod.fst).dedup

/-- The table of an item. -/
def itemTab (it : List (ℕ × Bool)) : List ℤ :=
  pairsZ (RingCSP.Group3.decNats ((it.take (it.length - (itemScope it).length)).map Prod.snd))

/-- The index of the assignment `β` of the scope `s`: `Σ_i 2^i β(s_i)`. -/
def yOf (s : List ℕ) (β : ℕ → Bool) : ℕ := Nat.ofDigits 2 (s.map fun x => if β x then 1 else 0)

/-- The value of an item at the assignment `β`. -/
def itemVal (it : List (ℕ × Bool)) (β : ℕ → Bool) : ℤ := (itemTab it).getD (yOf (itemScope it) β) 0

/-- An assignment of `0, …, n-1`, extended by `false`. -/
def extB {n : ℕ} (a : Fin n → Bool) (x : ℕ) : Bool := if h : x < n then a ⟨x, h⟩ else false

/-- The 0/1 table of the clause `cl` on the scope `s` (cut at `2^k` entries). -/
def clauseTab (k : ℕ) (cl : List (ℕ × Bool)) (s : List ℕ) : List ℤ :=
  (List.range (2 ^ min s.length k)).map fun y => if RCNF.clauseVal cl s y then 1 else 0

/-- The item of a clause (scope: its variables, deduplicated). -/
def clauseItem (k : ℕ) (cl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  wEnc (cl.map Prod.fst).dedup (clauseTab k cl (cl.map Prod.fst).dedup)

/-- The leaf instance: the items of the clauses of `G`, then the constraint items `Ct`. -/
def wLeafH (k : ℕ) (G Ct : RCNF) : RCNF := G.map (clauseItem k) ++ Ct

/-- The constraint items are usable at the leaves (with `n` variables, widths `≤ k`): nonempty
list, variables `< n`, every variable `< n` occurs, nonempty items with `≤ k` distinct variables. -/
def CtOK (k n : ℕ) (Ct : RCNF) : Prop :=
  Ct ≠ [] ∧ Ct.WF n ∧ Ct.Covers n ∧ ∀ cl ∈ Ct, cl ≠ [] ∧ (cl.map Prod.fst).dedup.length ≤ k

/-! ### The weighted tree -/

/-- The value of item `c` of `G` at the scope assignment `y`. -/
def wfn (G : RCNF) (c y : ℕ) : ℤ := (itemTab (G.getD c [])).getD y 0

/-- `wfn` in a commutative ring. -/
def wfnR {R : Type} [CommRing R] (G : RCNF) (c y : ℕ) : R := (wfn G c y : R)

/-- The value of the scope assignment `y` of item `c` at the view `w`. -/
def wLeaf (G : RCNF) (c : ℕ) (w : List ℕ) (y : ℕ) : ℤ :=
  if rtAgree G.scopes c (getL w) y then wfn G c y else 0

/-- The children of the weighted tree: those of `rcspTree`, except below `rtSum`. -/
def wChild : Node → ℕ → Node
  | .rtSum G c w, y => .leaf (wLeaf G c w y)
  | n, k => Node.child n k

/-- Away from `rtSum`, `wChild` is `Node.child`. -/
theorem wChild_eq (n : Node) (k : ℕ) (h : ∀ G c w, n ≠ .rtSum G c w) :
    wChild n k = Node.child n k := by
  cases n with
  | rtSum G c w => exact absurd rfl (h G c w)
  | _ => rfl

/-- The weighted tree: `rcspTree` with the leaf values below `rtSum` given by the item tables. -/
def wTree : TreeSpec Node where
  kind := Node.kind
  arity := Node.arity
  child := wChild
  leaf := Node.leafVal
  score := Node.score
  height := Node.height

/-- The weighted value of a leaf instance (in `ℤ`). -/
def cgZ (H : RCNF) : ℤ := (CG_rt H.scopes (wfn H)).Z

/-- The weighted leaf machine: on `(M, H)` the value of `leafRoot H` in `wTree` modulo `M`. -/
def wLeafM : Stepped (ℕ × RCNF) ℕ :=
  Stepped.mapIn (fun p : ℕ × RCNF => (p.1, leafRoot p.2)) wTree.evalM

end RingCSP.Group3W
