module

public import Mathlib

@[expose] public section

namespace RingCSP.Alg

/-- The kind of a tree node. -/
inductive Kind
  | sum
  | prod
  | leaf
  | choose
  deriving DecidableEq, Inhabited

/-- A lazily expanded arithmetic tree over the node type `Node`. -/
structure TreeSpec (Node : Type) where
  /-- The kind of a node. -/
  kind : Node → Kind
  /-- The number of children. -/
  arity : Node → ℕ
  /-- The `k`-th child (`k < arity n`). -/
  child : Node → ℕ → Node
  /-- The value of a leaf. -/
  leaf : Node → ℤ
  /-- The score of child `k` of a choose node (smaller is better). -/
  score : Node → ℕ → ℕ
  /-- An explicit height bound. -/
  height : Node → ℕ

namespace TreeSpec

variable {Node : Type} (T : TreeSpec Node)

/-- The least index `k < arity n` minimising `score n k` (`0` if `arity n = 0`). The scan keeps
the first minimum (strict comparison). -/
def argminIdx (n : Node) : ℕ :=
  (List.range (T.arity n)).foldl (fun best k => if T.score n k < T.score n best then k else best) 0

/-- Fuel semantics in a commutative ring `R`. With no fuel, a leaf still gives its value and any
other node gives `0`. -/
def valF {R : Type} [CommRing R] : ℕ → Node → R
  | 0, n => if T.kind n = Kind.leaf then (T.leaf n : R) else 0
  | f + 1, n =>
    match T.kind n with
    | .sum => ∑ k ∈ Finset.range (T.arity n), valF f (T.child n k)
    | .prod => ∏ k ∈ Finset.range (T.arity n), valF f (T.child n k)
    | .leaf => (T.leaf n : R)
    | .choose => valF f (T.child n (T.argminIdx n))

/-- Size of the evaluated tree with fuel `f`: `1` for a leaf (or when the fuel is exhausted),
`1 + Σ` children for sums and products, and `arity + 1 + size(argmin child)` for a choose node. -/
def tsize : ℕ → Node → ℕ
  | 0, _ => 1
  | f + 1, n =>
    match T.kind n with
    | .sum => 1 + ∑ k ∈ Finset.range (T.arity n), tsize f (T.child n k)
    | .prod => 1 + ∑ k ∈ Finset.range (T.arity n), tsize f (T.child n k)
    | .leaf => 1
    | .choose => T.arity n + 1 + tsize f (T.child n (T.argminIdx n))

/-- Nodes reachable from `root` through the children `k < arity n` of non-leaf nodes. -/
inductive Reach (root : Node) : Node → Prop
  | refl : Reach root root
  | step {n : Node} (k : ℕ) : Reach root n → T.kind n ≠ Kind.leaf → k < T.arity n →
      Reach root (T.child n k)

/-- The local recurrence of a meaning `mean` at the node `n`. -/
def LocalRec {R : Type} [CommRing R] (mean : Node → R) (n : Node) : Prop :=
  match T.kind n with
  | .sum => mean n = ∑ k ∈ Finset.range (T.arity n), mean (T.child n k)
  | .prod => mean n = ∏ k ∈ Finset.range (T.arity n), mean (T.child n k)
  | .leaf => mean n = (T.leaf n : R)
  | .choose => 0 < T.arity n ∧ ∀ k < T.arity n, mean (T.child n k) = mean n

/-- The height decreases along the children of the non-leaf node `n`; a non-leaf node has positive
height, and a choose node has at least one child (fix after the E02 counterexamples). -/
def HeightOK (n : Node) : Prop :=
  (T.kind n ≠ Kind.leaf → 0 < T.height n ∧ ∀ k < T.arity n, T.height (T.child n k) < T.height n) ∧
  (T.kind n = Kind.choose → 0 < T.arity n)

end TreeSpec

end RingCSP.Alg
