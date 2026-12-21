/-
Ring CSP paper, Lean specification: `cor:value` on single-tape Turing machines (statement only, no
proof).

Paper `cor:value`. For integers `r ≥ 1`, `d ≥ 2`: given `h ≥ 1` and an instance with constraints
of arity at most `r` over domains of size at most `d`, every constraint `c` carrying a cost
function `cost_c : Dom(S_c) → {0, 1, 2, …}`, decide whether some assignment has cost
`Σ_c cost_c(φ|_{S_c}) ≥ h`, in time `2^{O(d^r r log d · h/√log(2+h))}` plus time linear in the size
of the instance. The proof caps the costs at `h`, drops the constraints with zero cost, answers
yes if there are at least `d^r h` constraints left (random assignment), and otherwise computes the
generating function of the costs with `thm:rcsp-sqrt` (total width `< d^r r log d · h`, constraint
widths `≤ r log d`).

Model. As `cor:boolean` in `RingCSPSpecGroup3.lean`: a Cslib single-tape Turing machine, every step
counts, one machine for given `r` and `d` (fixed before `h` and the instance). Input and output
are binary words written in the tape alphabet `Γ` through an injective map `enc : Bool → Γ`.

Instances (`VInst`). The variables are `0, …, n − 1`; variable `x` has domain `{0, …, dom x − 1}`,
`dom x ≥ 1`, and the list `dom` has exactly `n` entries. A constraint (`VConstr`) has a scope, a
list of distinct variables in any order, and a table of natural numbers (the costs, unbounded,
written in binary). The table has exactly `Π_{x ∈ scope} dom x` entries; the cost of an assignment
`φ` is entry `tabIdx = φ(s_0) + dom(s_0) · (φ(s_1) + dom(s_1) · (…))` (mixed radix, first scope
variable least significant; for Boolean domains this is the index `Σ_i 2^i φ(s_i)` of
`RingCSPSpecGroup3.WConstr.val`). An empty scope has a table of one entry (a constant cost).
`WellFormed` makes `tabIdx` a bijection from the assignments of the scope onto the table indices.
An assignment is any `φ : ℕ → ℕ` with `φ x < dom x` for `x < n` (values outside `0, …, n − 1` are
read by no constraint).

Encoding (with `encNats`, a self-delimiting code of numbers: `true, b` per bit, then `false`).
The input word is `encNats (h :: I.nats)` with
`I.nats = n, dom 0, …, dom (n−1), |C|`, then per constraint `|scope|`, its variables, its table.
On well-formed instances this is injective: `n` gives the number of domain sizes, `|scope|` the
number of variables, and the domain sizes of the scope the number of table entries; so the input
word determines `h`, `n`, `dom`, the scopes in order and the tables (unlike an encoding without
counts, no two instances with different answers share an input word).

Output: the one-letter word `[enc b]`, with `b = true` iff some assignment has cost at least `h`.

Time bound (`vBound`): `c · ⌈2^{c₀ d^r r log₂ d · h / √log₂(2 + h)}⌉ + c · (|input| + 1)^e`.

Quantifiers: `∃ c₀ > 0, ∀ r ≥ 1, ∀ d ≥ 2, ∃ Γ M enc c e`. The constant `c₀` in the exponent is
absolute (the paper's `O(·)` has no subscript); the factor `c` and the degree `e` of the
preprocessing may depend on `r` and `d` (the paper fixes `r` and `d` first).

Deviations from the paper statement.
1. "plus time linear in the size of the instance" becomes "plus `c · (|input| + 1)^e`", a
   polynomial in the bit length of the input with a degree `e` depending on `r, d`. A single-tape
   machine cannot do the preprocessing (counting, comparing, moving tables) in linear time.
2. The paper's proof bounds the second phase by `2^{O(…)} · poly(h)`; on the machine it is also
   multiplied by a polynomial in the logarithm of the variable names (the reduced instance keeps
   or renumbers them) and by the machine overheads. All these are absorbed, by
   `a · b ≤ a² + b²`, into the two terms of `vBound`; this is why the bound is a sum of two terms
   with independent constants, not `2^{O(…)} · poly(|input|)`.
3. Instances are concrete: variables `0, …, n − 1` with `n` written in binary followed by all `n`
   domain sizes; domains `{0, …, dom x − 1}`; costs in mixed-radix tables. The bound `dom x ≤ d`
   is required of every variable, including those in no scope; `dom x ≥ 1` is required (the
   paper's domains are nonempty).
4. Scopes are lists without repetition, and the arity is the length of the scope (`≤ r`), as in
   `cor:boolean`. Constraints with empty scope and constraints with identically zero cost are
   allowed and counted in the arity hypothesis like the others.
5. `h ≥ 1` is an input (written in binary) and a hypothesis, as in the paper.
6. The answer is one output bit, not the optimal cost or an optimal assignment.
7. `log` is `Real.logb 2` and `d^r r log d · h` is a real number; the paper's logarithms are
   binary.
8. The constant `c₀` in the exponent is absolute (chosen before `r` and `d`), reading the paper's
   explicit `d^r r log d` factor; a literal reading of `O(·)` for fixed `r, d` would allow
   `c₀(r, d)`. This is the stronger form.
9. Every variable `0, …, n − 1` is encoded (with its domain size) even if it occurs in no scope, so
   the input length is at least `n`; this only makes the polynomial term more generous. The
   statement has content when `h` is small relative to `n` (then brute force, `d^n`, is too slow).
-/
module

public import RingCSP.SpecUniform

@[expose] public section

namespace RingCSPSpecValue

open RingCSPSpec RingCSPSpecUniform

/-- A constraint with a cost function: a scope (distinct variables, in any order) and a table of
costs. -/
structure VConstr where
  scope : List ℕ
  cost : List ℕ

/-- An instance with cost functions on the variables `0, …, n − 1`, with domain sizes `dom`. -/
structure VInst where
  n : ℕ
  dom : List ℕ
  C : List VConstr

namespace VInst

variable (I : VInst)

/-- The domain size of `x` (`1` outside `0, …, n − 1`; never read for well-formed instances). -/
def domOf (x : ℕ) : ℕ := I.dom.getD x 1

/-- The table index of the assignment `φ` on the scope `s`: mixed radix over the domain sizes,
first variable least significant. -/
def tabIdx (φ : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: s => φ x + I.domOf x * tabIdx φ s

/-- `n` domain sizes, all positive; scopes of variables below `n` without repetition; a table of
`Π_{x ∈ scope} dom x` costs for every constraint. -/
def WellFormed : Prop :=
  I.dom.length = I.n ∧ (∀ k ∈ I.dom, 1 ≤ k) ∧
  ∀ c ∈ I.C, (∀ x ∈ c.scope, x < I.n) ∧ c.scope.Nodup ∧
    c.cost.length = (c.scope.map I.domOf).prod

/-- `φ` is an assignment: every variable gets a value in its domain. -/
def IsAssign (φ : ℕ → ℕ) : Prop := ∀ x, x < I.n → φ x < I.domOf x

/-- The cost of the constraint `c` at `φ`: its table entry at `tabIdx`. -/
def costAt (c : VConstr) (φ : ℕ → ℕ) : ℕ := c.cost.getD (I.tabIdx φ c.scope) 0

/-- The cost `Σ_c cost_c(φ|_{S_c})` of an assignment. -/
def totalCost (φ : ℕ → ℕ) : ℕ := (I.C.map fun c => I.costAt c φ).sum

/-- Some assignment has cost at least `h`. -/
def HasCost (h : ℕ) : Prop := ∃ φ : ℕ → ℕ, I.IsAssign φ ∧ h ≤ I.totalCost φ

/-- The description of the instance as a list of numbers. -/
def nats : List ℕ :=
  [I.n] ++ I.dom ++ [I.C.length] ++
    (I.C.map fun c => c.scope.length :: c.scope ++ c.cost).flatten

end VInst

/-- The input word (before `enc`): `h`, then the instance. -/
def vInput (h : ℕ) (I : VInst) : List Bool := encNats (h :: I.nats)

/-- The sqrt-log rate of `cor:value`: `d^r · r · log₂ d · h / √log₂(2 + h)`. -/
noncomputable def vRate (r d h : ℕ) : ℝ :=
  (d : ℝ) ^ r * r * Real.logb 2 d * h / Real.sqrt (Real.logb 2 (2 + h))

/-- The time bound `c · ⌈2^{c₀ · vRate r d h}⌉ + c · (|input| + 1)^e`: the exponential phase plus the
polynomial preprocessing. -/
noncomputable def vBound (c₀ : ℝ) (r d c e h : ℕ) (I : VInst) : ℕ :=
  c * ⌈(2 : ℝ) ^ (c₀ * vRate r d h)⌉₊ + c * ((vInput h I).length + 1) ^ e

/-- The machine `M`, on the input word of every `h ≥ 1` and every well-formed instance `I` with
arities at most `r` and domain sizes at most `d`, halts within `T h I` steps with the one-letter
output `[enc b]`, where `b` says whether some assignment has cost at least `h`. -/
def DecidesValueWithin {Γ : Type} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (r d : ℕ) (T : ℕ → VInst → ℕ) : Prop :=
  ∀ (h : ℕ) (I : VInst), 1 ≤ h → I.WellFormed → (∀ k ∈ I.dom, k ≤ d) →
    (∀ c ∈ I.C, c.scope.length ≤ r) →
    ∃ b : Bool, (b = true ↔ I.HasCost h) ∧
      M.OutputsWithinTime ((vInput h I).map enc) [enc b] (T h I)

/-- Paper `cor:value`: an absolute constant `c₀` such that for all `r ≥ 1` and `d ≥ 2` one machine
decides whether some assignment has cost at least `h` within
`c · ⌈2^{c₀ d^r r log₂ d · h/√log₂(2+h)}⌉ + c · (|input| + 1)^e` steps. -/
def CorValue : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ r : ℕ, 1 ≤ r → ∀ d : ℕ, 2 ≤ d →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧ DecidesValueWithin M enc r d (vBound c₀ r d c e)

end RingCSPSpecValue
