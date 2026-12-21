module

public import RingCSP.Unif.UDefs

@[expose] public section

namespace RingCSP.Unif

namespace UTree

variable {Node O : Type} (T : UTree Node O)

/-- Reachability along executed edges: every child of a `sum`/`prod` node, and only the
`argminIdx` child of a `choose` node. -/
inductive ReachE (root : Node) : Node → Prop
  | refl : ReachE root root
  | step {n : Node} (k : ℕ) : ReachE root n → ¬ T.IsLeaf n → T.kind n ≠ .choose →
      k < T.arity n → ReachE root (T.child n k)
  | choose {n : Node} : ReachE root n → T.kind n = .choose → 0 < T.arity n →
      ReachE root (T.child n (T.argminIdx n))

end UTree

end RingCSP.Unif
