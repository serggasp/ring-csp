module

public import RingCSP.Alg.TreeDefs
public import StepMachineStatements

@[expose] public section

namespace RingCSP.Alg

open Groundwork

/-- The index of a kind (for polynomial-time certificates: `Kind` has no encoding). -/
def Kind.idx : Kind → ℕ
  | .sum => 0
  | .prod => 1
  | .leaf => 2
  | .choose => 3

/-- A frame of the evaluator: the node, the child index (scan position for choose nodes), the
accumulator, and the best index found so far (choose nodes). -/
abbrev EvFrame (Node : Type) : Type := Node × ℕ × ℕ × ℕ

/-- The evaluator's state without the modulus: a running stack or the final value. -/
abbrev EvRun (Node : Type) : Type := List (EvFrame Node) ⊕ ℕ

/-- The evaluator's state: the modulus and the run. -/
abbrev EvState (Node : Type) : Type := ℕ × EvRun Node

namespace TreeSpec

variable {Node : Type} (T : TreeSpec Node)

/-- The initial accumulator of a node. -/
def acc0 (M : ℕ) (n : Node) : ℕ := if T.kind n = Kind.prod then 1 % M else 0

/-- A freshly pushed frame. -/
def frame0 (M : ℕ) (n : Node) : EvFrame Node := (n, 0, T.acc0 M n, 0)

/-- The value of a leaf modulo `M`, in `[0, M)` for `M > 0`. -/
def leafMod (M : ℕ) (n : Node) : ℕ := (T.leaf n % (M : ℤ)).toNat

/-- Deliver the value `v` of a child to its parent's frame. -/
def absorb (M : ℕ) (fr : EvFrame Node) (v : ℕ) : EvFrame Node :=
  match T.kind fr.1 with
  | .sum => (fr.1, fr.2.1 + 1, (fr.2.2.1 + v) % M, fr.2.2.2)
  | .prod => (fr.1, fr.2.1 + 1, (fr.2.2.1 * v) % M, fr.2.2.2)
  | _ => (fr.1, fr.2.1 + 1, v, fr.2.2.2)

/-- Deliver the value `v` to the stack `rest` (halt with `v` if `rest` is empty). -/
def deliver (M v : ℕ) : List (EvFrame Node) → EvRun Node
  | [] => .inr v
  | fr :: rest => .inl (T.absorb M fr v :: rest)

/-- One step of the evaluator. -/
def evStep (M : ℕ) : EvRun Node → EvRun Node
  | .inr v => .inr v
  | .inl [] => .inl []
  | .inl ((n, k, acc, best) :: rest) =>
    match T.kind n with
    | .leaf => T.deliver M (T.leafMod M n) rest
    | .sum =>
      if k < T.arity n then .inl (T.frame0 M (T.child n k) :: (n, k, acc, best) :: rest)
      else T.deliver M acc rest
    | .prod =>
      if k < T.arity n then .inl (T.frame0 M (T.child n k) :: (n, k, acc, best) :: rest)
      else T.deliver M acc rest
    | .choose =>
      if k < T.arity n then
        .inl ((n, k + 1, acc, if T.score n k < T.score n best then k else best) :: rest)
      else if k = T.arity n then .inl (T.frame0 M (T.child n best) :: (n, k, acc, best) :: rest)
      else T.deliver M acc rest

/-- The evaluator as a step machine: input `(M, root)`, output the value of `root` modulo `M`. -/
def evalM [HasSize Node] : Stepped (ℕ × Node) ℕ where
  σ := EvState Node
  init p := (p.1, .inl [T.frame0 p.1 p.2])
  step s := (s.1, T.evStep s.1 s.2)
  out s := match s.2 with
    | .inr v => some v
    | .inl _ => none

end TreeSpec

end RingCSP.Alg
