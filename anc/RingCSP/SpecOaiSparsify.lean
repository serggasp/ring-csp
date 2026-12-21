/-
Ring CSP paper, Lean specification: the counting sparsification `lem:sparsify` (with its proof in
the appendix `app:sparsify`) of the OpenAI ETH preprint
(https://github.com/openai/math/tree/42907c9e999cc00d6abe7a50bfc1023250edd1b9/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026),
which the paper cites next to `lem:lemmaA` and uses in the proof of `thm:weighted-rate` (statements
only, no proofs).

## The statement of `lem:sparsify`

Fix `k ≥ 2`. Given a `k`-CNF on `n` declared variables with `m` clauses and a rational
`0 < σ ≤ 1`, a deterministic algorithm constructs a tree of `k`-CNFs on the same variables. An
assignment satisfies the input exactly when it satisfies one leaf formula, and it cannot satisfy
two distinct leaves. The tree has `poly_k(n, σ⁻¹) 2^{σ n}` nodes and depth `poly_k(n, σ⁻¹)`. In
every leaf each variable occurs at most `B` times, where `B` is an explicitly computed integer with
`B = O_k([σ⁻¹ log(2/σ)]^{k−1})`. Input normalisation uses `poly_k(n, m)` bit operations;
constructing the numerical parameters uses `poly_k(L_σ)` bit operations (`L_σ` the binary length
of the numerator and denominator of `σ`); thereafter, processing each node uses
`poly_k(n, log(2/σ))` bit operations.

## Model

The algorithm is split as in the preprint into three deterministic procedures, each a Cslib
single-tape Turing machine (every step counts; binary words through an injective `enc`):

* `norm`: the input normalisation (a `k`-CNF to a `k`-CNF on the same variables);
* `par`: the numerical parameters `(M, B)` from `σ = p/q`;
* `br`: one branching step at a node: `br M G = none` if `G` is a leaf, and
  `br M G = some (G_A, G_B)` (the two children) otherwise.

The tree is the one these procedures generate: its root is `norm F`, and the node at address
`w ∈ {false, true}*` is reached from the root by taking the first child for `false` and the
second for `true` (`nodeAt`). The statements are about the functions `norm, par, br` that the
machines compute; the tree properties are stated for that tree. So "the algorithm constructs a
tree" with the per-node bound is stated literally: building the whole tree (depth first or
breadth first) is a loop over the nodes that calls `br` once per node.

## Formulas

A literal is a pair `(v, b)` (variable `v`, `b = true` for the positive literal); a clause is a
list of literals (their disjunction), a CNF is a list of clauses. A CNF is on `n` declared
variables if all its variables are `< n` (`OnVars`), and it is a `k`-CNF if every clause has at
most `k` literals (`IsK`). An assignment is a function `ℕ → Bool` (only the values below `n`
matter for formulas on `n` declared variables). The number of occurrences of a variable `v` in `G`
is the number of clauses of `G` that contain a literal of `v` (`occ`).

Words: a literal `(v, b)` is the number `2v + (if b then 1 else 0)`; a CNF `G` on `n` declared
variables is `cnfNats n G = [n, |G|] ++ (|C₁| :: C₁) ++ …`. Inputs/outputs: `norm`: input
`encNats (cnfNats n F)`, output `encNats (cnfNats n (norm F))`; `par`: input `encNats [p, q]`,
output `encNats [M, B]`; `br`: input `encNats (M :: cnfNats n G)`, output `[false]` for `none`
and `true :: encNats (cnfNats n G_A ++ cnfNats n G_B)` for `some (G_A, G_B)`.

## Deviations from the preprint

1. `poly_k(·)` becomes `c (· + 1)^e` with constants `c, e` depending on `k` only (existential);
   the bound on the number of nodes is `c (n + q/p + 1)^e 2^{σ n}`, on the depth
   `c (n + q/p + 1)^e`, and `B ≤ c ((q/p) log₂(2q/p))^{k−1}` (`σ⁻¹ = q/p`).
2. The time bounds are polynomials in the input length: `norm` in `c (|input| + 1)^e` (the preprint:
   `poly_k(n, m)`; a clause of at most `k` literals on `n` variables has `O_k(log n)` bits, so the
   input of a formula without repeated literals has length `O_k(m log n)`; repeated literals are
   allowed in the input here and are paid for), `par` in `c (|input| + 1)^e` (the preprint:
   `poly_k(L_σ)`), `br` in `c (|input| + 1)^e` (the preprint: `poly_k(n, log(2/σ))`; every node
   is a normalised `k`-CNF on `n` variables, of `O_k(n^k)` clauses, so its input has length
   `poly_k(n, log M)`, and `log M = O_k(log(2/σ))`). The statements for `br` and `norm` hold for
   every encoded CNF, not only for the nodes of a tree; words that encode no input are not
   constrained.
3. The finiteness of the tree is part of the depth bound: no node has an address longer than the
   depth bound. The number of nodes is the number of addresses with a node.
4. Space is not stated (the preprint's lemma claims none; the depth-first traversal in polynomial
   space used in the proof of `prop:space` follows from the per-node bounds and the depth bound,
   but is not a target here).
5. `k ≥ 2` is fixed before the machines (`O_k`); `σ = p/q` with `1 ≤ p ≤ q`. `par` is
   unconstrained outside `1 ≤ p ≤ q`, and `br` may answer `none` on inputs that are not
   normalised `k`-CNFs or have `M < 2` (the machines still have to meet the time bound there).
6. Stated in addition, as the preprint proves them in `app:sparsify` and the proof of `prop:space`
   needs them: every node has an encoding of length `≤ c (n + 1)^e` (at most `O_k(n^k)`
   normalised clauses), and `M ≤ c σ⁻¹ log₂(2/σ)`. Without them the per-node time
   `c (|input| + 1)^e` would not be the preprint's `poly_k(n, log(2/σ))`. One constant pair `c, e`
   serves all bounds (a harmless maximum of the preprint's `C n` and `(C n + 1)²`).
7. Harmless details: clauses are lists, so `IsK` counts repeated literals and `occ` counts repeated
   clauses (both only strengthen or narrow trivially); distinct leaves are distinct addresses; the
   sentence "the input count is the sum of the leaf counts" follows from the partition, disjointness
   and `OnVars n` and is not stated; `norm` and `br` as functions do not receive `n` (the branching
   rule does not use it); `m` does not occur in the bounds. "Bit operations" become single-tape
   steps (a polynomial overhead, absorbed in `e`).
-/
module

public import RingCSP.SpecSpace2

@[expose] public section

namespace RingCSPSpecOaiSparsify

open RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2

/-- A literal: a variable and a sign (`true`: positive). -/
abbrev Lit : Type := ℕ × Bool

/-- A clause: the disjunction of its literals. -/
abbrev Clause : Type := List Lit

/-- A CNF: the conjunction of its clauses. -/
abbrev CNF : Type := List Clause

/-- An assignment satisfies a literal. -/
def satLit (a : ℕ → Bool) (l : Lit) : Prop := a l.1 = l.2

/-- An assignment satisfies a CNF. -/
def Sat (a : ℕ → Bool) (G : CNF) : Prop := ∀ C ∈ G, ∃ l ∈ C, satLit a l

/-- All variables are `< n` (`n` declared variables). -/
def OnVars (n : ℕ) (G : CNF) : Prop := ∀ C ∈ G, ∀ l ∈ C, l.1 < n

/-- Every clause has at most `k` literals. -/
def IsK (k : ℕ) (G : CNF) : Prop := ∀ C ∈ G, C.length ≤ k

/-- The number of clauses of `G` that contain a literal of the variable `v`. -/
def occ (G : CNF) (v : ℕ) : ℕ := (G.filter fun C => C.any fun l => l.1 == v).length

/-- A literal as a number. -/
def litNat (l : Lit) : ℕ := 2 * l.1 + if l.2 then 1 else 0

/-- A CNF on `n` declared variables as a list of numbers. -/
def cnfNats (n : ℕ) (G : CNF) : List ℕ :=
  [n, G.length] ++ (G.map fun C => C.length :: C.map litNat).flatten

/-- The node at address `w` of the tree generated by `br` from the root `G`: `false` takes the
first child, `true` the second; `none` if the path leaves the tree. -/
def nodeAt (br : CNF → Option (CNF × CNF)) : CNF → List Bool → Option CNF
  | G, [] => some G
  | G, b :: w => match br G with
    | none => none
    | some p => nodeAt br (if b then p.2 else p.1) w

/-- The address `w` is a leaf of the tree generated by `br` from `G`. -/
def IsLeaf (br : CNF → Option (CNF × CNF)) (G : CNF) (w : List Bool) : Prop :=
  ∃ H, nodeAt br G w = some H ∧ br H = none

/-- The number of nodes of the tree generated by `br` from `G`, among the addresses of length
`≤ D`. -/
def nodeCount (br : CNF → Option (CNF × CNF)) (G : CNF) (D : ℕ) : ℕ :=
  (((Finset.range (D + 1)).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Bool)).image List.ofFn).filter
      fun w => (nodeAt br G w).isSome).card

/-- A single-tape machine maps the input word `inp x` to the output word `out x` within time
`T x`, for every `x`. -/
def TMOn {α : Type} (inp out : α → List Bool) (T : α → ℕ) : Prop :=
  ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
    (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ),
    Function.Injective enc ∧ ∀ x, M.OutputsWithinTime ((inp x).map enc) ((out x).map enc) (T x)

/-- The output word of a branching step. -/
def brWord (n : ℕ) : Option (CNF × CNF) → List Bool
  | none => [false]
  | some p => true :: encNats (cnfNats n p.1 ++ cnfNats n p.2)

/-- The polynomial `c (x + 1)^e`. -/
noncomputable def polyR (c e : ℕ) (x : ℝ) : ℝ := c * (x + 1) ^ e

/-- The common bound `c (n + q/p + 1)^e` on the depth and the polynomial factor of the number of
nodes. -/
noncomputable def oaiD (c e n p q : ℕ) : ℝ := polyR c e (n + (q : ℝ) / p)

/-- The order `(q/p) log₂(2q/p)` of `M`, that is `σ⁻¹ log₂(2/σ)` for `σ = p/q`. -/
noncomputable def oaiOrder (p q : ℕ) : ℝ := (q : ℝ) / p * Real.logb 2 (2 * (q : ℝ) / p)

/-- **`lem:sparsify` of the OpenAI ETH preprint**, for a fixed `k ≥ 2`: the normalisation `norm`,
the parameters `par` and the branching step `br` are computed by single-tape machines within the
stated times, and for every `k`-CNF `F` on `n` declared variables and every `σ = p/q ∈ (0, 1]`,
with `(M, B) = par p q`, the tree generated by `br M` from `norm F` consists of `k`-CNFs on `n`
declared variables, has depth and number of nodes as stated, its leaves partition the satisfying
assignments of `F`, and every variable occurs at most `B` times in every leaf, with
`B ≤ c ((q/p) log₂(2q/p))^{k−1}`. The machines may depend on `k`; they do not depend on `n`, `F`,
`p`, `q`. -/
def OaiSparsify (k : ℕ) : Prop :=
  ∃ (norm : CNF → CNF) (par : ℕ → ℕ → ℕ × ℕ) (br : ℕ → CNF → Option (CNF × CNF)) (c e : ℕ),
    -- the three procedures as machines
    TMOn (fun x : ℕ × CNF => encNats (cnfNats x.1 x.2))
      (fun x => encNats (cnfNats x.1 (norm x.2)))
      (fun x => c * ((encNats (cnfNats x.1 x.2)).length + 1) ^ e) ∧
    TMOn (fun x : ℕ × ℕ => encNats [x.1, x.2])
      (fun x => encNats [(par x.1 x.2).1, (par x.1 x.2).2])
      (fun x => c * ((encNats [x.1, x.2]).length + 1) ^ e) ∧
    TMOn (fun x : ℕ × ℕ × CNF => encNats (x.1 :: cnfNats x.2.1 x.2.2))
      (fun x => brWord x.2.1 (br x.1 x.2.2))
      (fun x => c * ((encNats (x.1 :: cnfNats x.2.1 x.2.2)).length + 1) ^ e) ∧
    -- the tree
    ∀ (n : ℕ) (F : CNF), OnVars n F → IsK k F →
      ∀ p q : ℕ, 1 ≤ p → p ≤ q →
        (∀ w H, nodeAt (br (par p q).1) (norm F) w = some H →
          OnVars n H ∧ IsK k H ∧ (w.length : ℝ) ≤ oaiD c e n p q ∧
            ((encNats (cnfNats n H)).length : ℝ) ≤ polyR c e n) ∧
        (nodeCount (br (par p q).1) (norm F) ⌊oaiD c e n p q⌋₊ : ℝ) ≤
          oaiD c e n p q * (2 : ℝ) ^ ((p : ℝ) / q * n) ∧
        (∀ a : ℕ → Bool, Sat a F ↔ ∃ w H, nodeAt (br (par p q).1) (norm F) w = some H ∧
          br (par p q).1 H = none ∧ Sat a H) ∧
        (∀ (a : ℕ → Bool) w w' H H', nodeAt (br (par p q).1) (norm F) w = some H →
          br (par p q).1 H = none → Sat a H → nodeAt (br (par p q).1) (norm F) w' = some H' →
          br (par p q).1 H' = none → Sat a H' → w = w') ∧
        (∀ w H, nodeAt (br (par p q).1) (norm F) w = some H → br (par p q).1 H = none →
          ∀ v, occ H v ≤ (par p q).2) ∧
        ((par p q).1 : ℝ) ≤ c * oaiOrder p q ∧
        ((par p q).2 : ℝ) ≤ c * oaiOrder p q ^ (k - 1)

/-- `lem:sparsify` for every `k ≥ 2` (the machines, `norm`, `par`, `br` and `c, e` depend on `k`). -/
def OaiSparsifyAll : Prop := ∀ k, 2 ≤ k → OaiSparsify k

end RingCSPSpecOaiSparsify
