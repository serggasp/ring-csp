/-
Ring CSP paper, Lean specification: `cor:weighted`, `cor:boolean` and `cor:wide` on single-tape
Turing machines (statements only, no proofs).

Model. As `cor:main` in `RingCSPSpec.lean`: a Cslib single-tape Turing machine, every step counts, the
machine is fixed before the instance (for given `k`, `δ`, ...), and the time bound is
`c · ⌈2^{δ ·(size parameter)}⌉ · (|input| + 1)^e`. Inputs and outputs are binary words, written in
the tape alphabet `Γ` through an injective map `Bool → Γ`.

Instances. The variables are `0, …, n − 1`, and `n` is part of the input, written in unary (so
`n` is at most the input length); variables that occur nowhere are counted, as in the paper,
where `F` is a formula "on `n` variables".
* A clause is a list of literals `(x, b)`: `b = true` is the positive literal `x`. Clauses are
  lists: repeated literals, complementary literals, repeated clauses and empty clauses are
  allowed, and the length of a clause counts repetitions (the paper's clauses have distinct
  variables; the proofs normalise first, which only shortens clauses).
* A weighted constraint (`cor:weighted`, `cor:wide`) has a scope (a list of distinct variables)
  and a table of `2^{|scope|}` integers; the value at an assignment `φ` is entry `Σ_i 2^i φ(s_i)`
  of the table (`s_i` the `i`-th variable of the scope, `φ(s_i) ∈ {0, 1}`). Its width is the size of
  its scope (all domains are Boolean), and `L` is the sum of the widths. The integers are written
  in binary (sign, then the absolute value), so they may be large; the output is the exact
  integer `Z_C(F) = Σ_{φ ⊨ F} Π_c f_c(φ)` over all `2^n` assignments.
* A CSP instance (`cor:boolean`) has domain sizes `d_x ≥ 1` and constraints given by a scope and
  the list of allowed tuples (each of the length of the scope); the output is the number of
  solutions.

Encodings: `encNats` of `RingCSPSpecUniform.lean` (a number is `true, b` per bit, then `false`).
* weighted instance: `1` written `n` times, then `0`, then `|F|`, then per clause its length and `2x + [b]` per literal, then `|C|`,
  then per constraint its scope size, its variables, and per table entry its sign (`1` for
  negative) and absolute value;
* CSP instance: `n`, the `d_x`, `|C|`, then per constraint its scope size, its variables, the
  number of allowed tuples and their entries.
* output: a natural number as `Nat.bits` (`RingCSPSpec.natWord`); an integer as its sign bit followed by
  `natWord` of its absolute value.

Statements: `cor:weighted` (and its "in particular": the weighted model count, unary constraints,
at most one per variable, time `2^{δ n}`; it follows from `cor:weighted` as `L ≤ n`),
`cor:boolean`, `cor:wide`.
-/
module

public import RingCSP.SpecUniform

@[expose] public section

namespace RingCSPSpecGroup3

open RingCSPSpec RingCSPSpecUniform

/-! ## Weighted instances -/

/-- A weighted constraint: a scope and a table of integers. -/
structure WConstr where
  scope : List ℕ
  table : List ℤ

/-- The value of a constraint at an assignment: the table entry with index `Σ_i 2^i φ(s_i)`. -/
def WConstr.val (c : WConstr) (φ : ℕ → Bool) : ℤ :=
  c.table.getD (Nat.ofDigits 2 (c.scope.map fun x => if φ x then 1 else 0)) 0

/-- A CNF formula with weighted constraints on the variables `0, …, n − 1`. -/
structure WInst where
  n : ℕ
  F : List (List (ℕ × Bool))
  C : List WConstr

namespace WInst

variable (I : WInst)

/-- Every variable is below `n`, scopes have no repetition, tables have `2^{|scope|}` entries. -/
def WellFormed : Prop :=
  (∀ cl ∈ I.F, ∀ l ∈ cl, l.1 < I.n) ∧
  ∀ c ∈ I.C, (∀ x ∈ c.scope, x < I.n) ∧ c.scope.Nodup ∧ c.table.length = 2 ^ c.scope.length

/-- The total width `L` of the constraints. -/
def totalWidth : ℕ := (I.C.map fun c => c.scope.length).sum

/-- An assignment satisfies the formula. -/
def Sat (φ : ℕ → Bool) : Prop := ∀ cl ∈ I.F, ∃ l ∈ cl, φ l.1 = l.2

/-- The assignment of `0, …, n − 1` given by `φ`, extended by `false`. -/
def asgn (φ : Fin I.n → Bool) : ℕ → Bool := fun x => if h : x < I.n then φ ⟨x, h⟩ else false

/-- `Z_C(F) = Σ_{φ ⊨ F} Π_c f_c(φ)`. -/
noncomputable def Z : ℤ := by
  classical
  exact ∑ φ : Fin I.n → Bool,
    if I.Sat (I.asgn φ) then (I.C.map fun c => c.val (I.asgn φ)).prod else 0

/-- The description of the instance as a list of numbers. -/
def nats : List ℕ :=
  List.replicate I.n 1 ++ [0, I.F.length] ++
    (I.F.map fun cl => cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0).flatten ++
    [I.C.length] ++
    (I.C.map fun c => c.scope.length :: c.scope ++
      (c.table.map fun z => [if z < 0 then 1 else 0, z.natAbs]).flatten).flatten

end WInst

/-- The output word of an integer: its sign bit (`true` for negative), then `natWord |z|`. -/
def intWord (z : ℤ) : List Bool := decide (z < 0) :: natWord z.natAbs

/-- The machine `M`, on the description of every instance `I` with `P I`, halts with the output
word of `Z_C(F)` within `T I` steps. -/
def WComputesWithin {Γ : Type} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (P : WInst → Prop) (T : WInst → ℕ) :
    Prop :=
  ∀ I : WInst, I.WellFormed → P I →
    M.OutputsWithinTime ((encNats I.nats).map enc) ((intWord I.Z).map enc) (T I)

/-- The time bound `c · ⌈2^{δ s}⌉ · (|input| + 1)^e`. -/
noncomputable def wBound (δ : ℝ) (c e : ℕ) (s : WInst → ℕ) (I : WInst) : ℕ :=
  c * ⌈(2 : ℝ) ^ (δ * s I)⌉₊ * ((encNats I.nats).length + 1) ^ e

/-- Paper `cor:weighted`: for every `k ≥ 2` and `δ > 0`, `Z_C(F)` for a `k`-CNF formula `F` on `n`
variables and constraints of width at most `k` and total width `L`, in time
`O(2^{δ(n + L)})` times a polynomial in the input length. -/
def CorWeighted : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      WComputesWithin M enc
        (fun I => (∀ cl ∈ I.F, cl.length ≤ k) ∧ ∀ c ∈ I.C, c.scope.length ≤ k)
        (wBound δ c e fun I => I.n + I.totalWidth)

/-- Paper `cor:weighted`, "in particular": the weighted model count (literal weights: unary
constraints, at most one on each variable) in time `O(2^{δ n})` times a polynomial in the input
length. -/
def CorWeightedModelCount : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      WComputesWithin M enc
        (fun I => (∀ cl ∈ I.F, cl.length ≤ k) ∧ (∀ c ∈ I.C, c.scope.length = 1) ∧
          (I.C.map fun c => c.scope).Nodup)
        (wBound δ c e fun I => I.n)

/-- Paper `cor:wide`: for all `k ≥ 2`, `c₀ ≥ 1` and `δ > 0`, `Z_C(F)` for constraints of width at
most `k` and a CNF formula `F` in which at most `c₀ (n + L)` clauses have more than `k` literals,
in time `O(2^{δ(n + L)})` times a polynomial in the input length. -/
def CorWide : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ c₀ : ℕ, 1 ≤ c₀ → ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      WComputesWithin M enc
        (fun I => (∀ c ∈ I.C, c.scope.length ≤ k) ∧
          (I.F.filter fun cl => k < cl.length).length ≤ c₀ * (I.n + I.totalWidth))
        (wBound δ c e fun I => I.n + I.totalWidth)

/-! ## CSP instances (`cor:boolean`) -/

/-- A constraint of a CSP instance: a scope and the allowed tuples of values. -/
structure CConstr where
  scope : List ℕ
  allowed : List (List ℕ)

/-- A CSP instance on the variables `0, …, n − 1` with domains `{0, …, dom x − 1}`. -/
structure CSPInst where
  n : ℕ
  dom : List ℕ
  C : List CConstr

namespace CSPInst

variable (I : CSPInst)

/-- `n` domain sizes, all positive; scopes of variables below `n` without repetition. -/
def WellFormed : Prop :=
  I.dom.length = I.n ∧ (∀ d ∈ I.dom, 1 ≤ d) ∧
  ∀ c ∈ I.C, (∀ x ∈ c.scope, x < I.n) ∧ c.scope.Nodup ∧
    ∀ t ∈ c.allowed, t.length = c.scope.length

/-- The domain size of `x`. -/
def domOf (x : Fin I.n) : ℕ := I.dom.getD x 1

/-- An assignment is a solution: every constraint allows its tuple. -/
def IsSol (φ : (x : Fin I.n) → Fin (I.domOf x)) : Prop :=
  ∀ c ∈ I.C, (c.scope.map fun x => if h : x < I.n then (φ ⟨x, h⟩ : ℕ) else 0) ∈ c.allowed

/-- The number of solutions. -/
noncomputable def numSol : ℕ := by
  classical
  exact (Finset.univ.filter fun φ : (x : Fin I.n) → Fin (I.domOf x) => I.IsSol φ).card

/-- The description of the instance as a list of numbers. -/
def nats : List ℕ :=
  [I.n] ++ I.dom ++ [I.C.length] ++
    (I.C.map fun c => c.scope.length :: c.scope ++ c.allowed.length :: c.allowed.flatten).flatten

end CSPInst

/-- The time bound `c · ⌈2^{δ n}⌉ · (|input| + 1)^e`. -/
noncomputable def cBound (δ : ℝ) (c e : ℕ) (I : CSPInst) : ℕ :=
  c * ⌈(2 : ℝ) ^ (δ * I.n)⌉₊ * ((encNats I.nats).length + 1) ^ e

/-- Paper `cor:boolean`: for all `r ≥ 1`, `d ≥ 2` and `δ > 0`, the number of solutions of a CSP
instance with `n` variables, domains of size at most `d` and constraints of arity at most `r`, in
time `O(2^{δ n})` times a polynomial in the input length. -/
def CorBoolean : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : CSPInst, I.WellFormed → (∀ x ∈ I.dom, x ≤ d) → (∀ c ∈ I.C, c.scope.length ≤ r) →
        M.OutputsWithinTime ((encNats I.nats).map enc) ((natWord I.numSol).map enc)
          (cBound δ c e I)

end RingCSPSpecGroup3
