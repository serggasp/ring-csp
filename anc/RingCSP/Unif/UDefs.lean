module

public import Mathlib
public import RingCSP.Rcsp.Oracle

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp

/-- The kind of a node. -/
inductive UKind
  | sum
  | prod
  | const
  | eval
  | choose
  deriving DecidableEq, Inhabited, Repr

/-- A lazily expanded ring tree with integer and oracle leaves. -/
structure UTree (Node O : Type) where
  /-- The kind of a node. -/
  kind : Node → UKind
  /-- The number of children. -/
  arity : Node → ℕ
  /-- The `k`-th child (`k < arity n`). -/
  child : Node → ℕ → Node
  /-- The value of a `const` leaf. -/
  cval : Node → ℤ
  /-- The query of an `eval` leaf. -/
  ev : Node → O
  /-- The score of child `k` of a choose node (smaller is better). -/
  score : Node → ℕ → ℕ
  /-- An explicit height bound. -/
  height : Node → ℕ

/-! ### Integer constants (Horner) -/

/-- Horner steps for the bits `bs` (most significant first): `cur` holds the value so far, `one`
holds `1`, and `b` is the index of the next instruction. -/
def hornerSteps {O : Type} (one : ℕ) : List Bool → ℕ → ℕ → List (OInstr O)
  | [], _, _ => []
  | x :: bs, cur, b =>
    if x then .add cur cur :: .add b one :: hornerSteps one bs (b + 1) (b + 2)
    else .add cur cur :: hornerSteps one bs b (b + 1)

/-- The natural number `k`, emitted after `b` instructions. -/
def emitNat {O : Type} (k : ℕ) (b : ℕ) : List (OInstr O) :=
  if k = 0 then [.zero] else .one :: hornerSteps b (Nat.bits k).reverse.tail b (b + 1)

/-- The integer `z`, emitted after `b` instructions. -/
def emitConst {O : Type} (z : ℤ) (b : ℕ) : List (OInstr O) :=
  if 0 ≤ z then emitNat z.toNat b
  else emitNat z.natAbs b ++ [.neg (b + (emitNat (O := O) z.natAbs b).length - 1)]

/-! ### Combining the children of a sum or product -/

/-- One child: `E k b'` emits child `k` after `b'` instructions; the state is the program so far
(placed after `b` instructions) and the index of the running result. -/
def combStep {O : Type} (E : ℕ → ℕ → List (OInstr O)) (isMul : Bool) (b : ℕ)
    (st : List (OInstr O) × Option ℕ) (k : ℕ) : List (OInstr O) × Option ℕ :=
  match st.2 with
  | none => (st.1 ++ E k (b + st.1.length), some (b + st.1.length + (E k (b + st.1.length)).length - 1))
  | some a =>
    (st.1 ++ E k (b + st.1.length) ++
        [if isMul then .mul a (b + st.1.length + (E k (b + st.1.length)).length - 1)
         else .add a (b + st.1.length + (E k (b + st.1.length)).length - 1)],
      some (b + st.1.length + (E k (b + st.1.length)).length))

/-- The program of a sum (`isMul = false`) or product of the children `0, …, a-1`. -/
def combine {O : Type} (E : ℕ → ℕ → List (OInstr O)) (isMul : Bool) (a b : ℕ) :
    List (OInstr O) :=
  match ((List.range a).foldl (combStep E isMul b) ([], none)).2 with
  | none => [if isMul then .one else .zero]
  | some _ => ((List.range a).foldl (combStep E isMul b) ([], none)).1

namespace UTree

variable {Node O : Type} (T : UTree Node O)

/-- The least index `k < arity n` minimising `score n k` (`0` if `arity n = 0`); first minimum. -/
def argminIdx (n : Node) : ℕ :=
  (List.range (T.arity n)).foldl (fun best k => if T.score n k < T.score n best then k else best) 0

/-- Fuel semantics in a commutative ring, oracle answered by `env`. -/
def valU {R : Type} [CommRing R] (env : O → R) : ℕ → Node → R
  | 0, n =>
    match T.kind n with
    | .const => (T.cval n : R)
    | .eval => env (T.ev n)
    | .prod => 1
    | _ => 0
  | f + 1, n =>
    match T.kind n with
    | .sum => ∑ k ∈ Finset.range (T.arity n), valU env f (T.child n k)
    | .prod => ∏ k ∈ Finset.range (T.arity n), valU env f (T.child n k)
    | .const => (T.cval n : R)
    | .eval => env (T.ev n)
    | .choose => valU env f (T.child n (T.argminIdx n))

/-- The emitted program of `n` with fuel `f`, placed after `b` instructions. -/
def emitF : ℕ → Node → ℕ → List (OInstr O)
  | 0, n, b =>
    match T.kind n with
    | .const => emitConst (T.cval n) b
    | .eval => [.eval (T.ev n)]
    | .prod => [.one]
    | _ => [.zero]
  | f + 1, n, b =>
    match T.kind n with
    | .sum => combine (fun k b' => emitF f (T.child n k) b') false (T.arity n) b
    | .prod => combine (fun k b' => emitF f (T.child n k) b') true (T.arity n) b
    | .const => emitConst (T.cval n) b
    | .eval => [.eval (T.ev n)]
    | .choose => emitF f (T.child n (T.argminIdx n)) b

/-- The program length.length = ulen f n`). -/
def ulen : ℕ → Node → ℕ
  | 0, n =>
    match T.kind n with
    | .const => (emitConst (O := O) (T.cval n) 0).length
    | _ => 1
  | f + 1, n =>
    match T.kind n with
    | .sum =>
      if T.arity n = 0 then 1
      else (∑ k ∈ Finset.range (T.arity n), ulen f (T.child n k)) + (T.arity n - 1)
    | .prod =>
      if T.arity n = 0 then 1
      else (∑ k ∈ Finset.range (T.arity n), ulen f (T.child n k)) + (T.arity n - 1)
    | .const => (emitConst (O := O) (T.cval n) 0).length
    | .eval => 1
    | .choose => ulen f (T.child n (T.argminIdx n))

/-- The work of the emitter (Part B's `tsize`, with constants charged by their length): a choose
node pays its scan `arity + 1`. -/
def uwork : ℕ → Node → ℕ
  | 0, n =>
    match T.kind n with
    | .const => (emitConst (O := O) (T.cval n) 0).length
    | _ => 1
  | f + 1, n =>
    match T.kind n with
    | .sum => 1 + ∑ k ∈ Finset.range (T.arity n), uwork f (T.child n k)
    | .prod => 1 + ∑ k ∈ Finset.range (T.arity n), uwork f (T.child n k)
    | .const => (emitConst (O := O) (T.cval n) 0).length
    | .eval => 1
    | .choose => T.arity n + 1 + uwork f (T.child n (T.argminIdx n))

/-- A leaf node. -/
def IsLeaf (n : Node) : Prop := T.kind n = .const ∨ T.kind n = .eval

/-- Nodes reachable from `root` through the children `k < arity n` of non-leaf nodes. -/
inductive Reach (root : Node) : Node → Prop
  | refl : Reach root root
  | step {n : Node} (k : ℕ) : Reach root n → ¬ T.IsLeaf n → k < T.arity n →
      Reach root (T.child n k)

/-- The local recurrence of a meaning `mean` at `n`. -/
def LocalRec {R : Type} [CommRing R] (env : O → R) (mean : Node → R) (n : Node) : Prop :=
  match T.kind n with
  | .sum => mean n = ∑ k ∈ Finset.range (T.arity n), mean (T.child n k)
  | .prod => mean n = ∏ k ∈ Finset.range (T.arity n), mean (T.child n k)
  | .const => mean n = (T.cval n : R)
  | .eval => mean n = env (T.ev n)
  | .choose => 0 < T.arity n ∧ ∀ k < T.arity n, mean (T.child n k) = mean n

/-- The height decreases along the children of a non-leaf node; choose nodes have a child. -/
def HeightOK (n : Node) : Prop :=
  (¬ T.IsLeaf n → 0 < T.height n ∧ ∀ k < T.arity n, T.height (T.child n k) < T.height n) ∧
  (T.kind n = .choose → 0 < T.arity n)

end UTree

end RingCSP.Unif
