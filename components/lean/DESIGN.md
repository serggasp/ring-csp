# Lean formalisation of Paper II: design

Paper: `../paper/main.tex` (83 environments of kind theorem,
lemma, corollary or proposition; Appendix A starts at `\appendix`, line 4808). Shared definitions:
[`PaperII/Defs.lean`](PaperII/Defs.lean). Toolchain and pins: [`lean-toolchain`](lean-toolchain)
(Lean 4.36.0) and the Lean development of the #ETH refutation paper (`../../refutation/anc`) (Mathlib `fc4f59e`, Cslib, Physlib,
Algolean), required by path in [`lakefile.toml`](lakefile.toml).

State: **planned**. No statement has been reviewed or approved. Nothing here is a proof.

## 1. Decisions taken and their source

* Model (coordinator, 2026-12-29, owner away; the owner may switch to a machine model later):
  operation counts of straight-line programs as in G1 Part A (`RingCSPSpec.Shape`, `RingCSPSpec.Alg`,
  `RingCSPSpec.ComputesWithin`, `RingCSPSpecProg`), reusing the proved `RingCSP.Rcsp.thm_rcsp_sqrt`
  (`RingCSPSpec.ThmRcspSqrt`) for `thm:engine`; the cost model sits behind a small interface.
* Tandon's theorem `thm:tandon` is the named hypothesis `PaperII.TandonHyp M` (a `Prop`, never an
  axiom) until Appendix A is formalised; every statement that uses it says so in its docstring.
* Statement approval: two passing reviews from fresh contexts before any proof search; frozen
  after approval.

Section 2 explains why the decided model, read literally, cannot carry the paper's running-time
claims, and the three-tier design proposed in response. This needs a decision by the coordinator
(or the owner) before batch 2; batch 1 is unaffected.

## 2. Cost model

### 2.1 What the paper claims

Only `thm:engine` (and, inside the proof of `lem:network`, its use) is a bound in *operations over
an arbitrary commutative ring*. Every other algorithmic statement (all of sections 3 to 7 and the
reductions of Appendix A) is a bound on *running time* (bit complexity) on a discrete input (a
graph, an instance over `ℚ`, `ℚ[z]` or `ℤ/2^Kℤ` with explicit values), almost always with a
polynomial-space clause. The paper says explicitly (Open problems, line ~4745) that whether the
component polynomial is computable with `2^{O(S/√log S)}` operations over every commutative ring
is open: the ring-generic versions of its results are not claimed.

### 2.2 Asymptotic notation

All constants are uniform over the family of inputs that the statement describes; constants may
depend on the quantities the statement declares fixed (`B`, `C`, `k`, `p`, `r`, `D`, `ε`, ...)
and on the exponent `c` of an encoding hypothesis "length `P^{O(1)}`", which becomes
`∀ c, (size ≤ P^c → ...)` with the constant chosen after `c`.

* "time `2^{O(E)}`" is `TimeModel.WithinExp M P F E`: `∃ K > 0`, an algorithm with time at most
  `2^{K (E x + 1)}` on every `x ∈ F`. The `+ 1` costs nothing when `E` is bounded below by a
  positive constant on `F` (true for `τ̂, τ, ψ_k` at `S ≥ 1`, e.g. `τ̂(1) = 4/√2`) and avoids a
  zero bound on degenerate inputs.
* "time `O(T)`" is `TimeModel.WithinO`: `∃ K > 0`, time `≤ K (T x + 1)`.
* "`2^{O(E)}` operations" is `RingCostModel.WithinExp`.
* `o(1)`, `2^{o(n)}` (only in `prop:dense`, `cor:directed-multiway-cuts` (last sentence) and
  Appendix A parameters `N^{3/4+o(1)}`): `∀ ε > 0, ∃ N₀, ∀ x ∈ F, N x ≥ N₀ → ...`; a hypothesis
  `2^{o(n)} m^{O(1)}` becomes `∃ d, ∀ ε > 0, ∃ K, time ≤ K 2^{ε n} (m+1)^d`.
* `ℓ, λ, τ̂, τ, ψ_k, ℓ_w, E_w, E'_w` are defined exactly as in the paper (`Defs.lean` §A), with
  `⌈log₂ y⌉ = Nat.clog 2 y` and real logarithms elsewhere; no rounding is added.

### 2.3 The interface, and why the straight-line reading is vacuous for running time

`Defs.lean` §B has two interfaces.

* `RingProblem` / `RingCostModel`: input = *structure* `σ` (inspected freely) + *ring data* given
  by an oracle `Q σ → R` over every commutative ring `R`. The instance `slp` is G1 Part A
  (programs of `RingCSPSpecGroup2.OInstr`, run by `runO`, length = cost, correct over every ring and
  oracle). `rcspProblem` is the Ring CSP problem; the bridge
  `slp.Within rcspProblem {S | S.Reduced} T ↔ ∃ A, ∀ S, S.Reduced → ComputesWithin A S T` is the
  first obligation of batch 1, after which `thm:engine` is `RingCSP.Rcsp.thm_rcsp_sqrt`.
* `Problem` / `TimeModel`: discrete input, output `spec x`, size `size x`;
  `Within P F T` = one algorithm, fixed before the input, correct within `T x` on `F`. Only a
  monotonicity law is required now. **No instance is provided.**

The straight-line reading of `TimeModel` ("for every input `x` a program of ring operations,
without oracle, outputting `spec x` within `T x` operations"; `SlpIntWithin` in `Defs.lean`) is
vacuous: a program may depend on the whole input, so it can output any integer `N` with
`O(log |N|)` operations by binary expansion. Every count in the paper is below `2^{poly(n)}`, so
every time claim with a bound `≥ poly(n)` would hold trivially. The same happens for every
non-uniform variant (oracle calls to a Tandon black box, rational constants in the generated
instances, decision trees measured by depth): as long as the algorithm may depend on the input
without charge, it can hard-code the answer. The G1 project met the same issue and used
Cslib single-tape machines (Part B, `RingCSPSpecUniform`) for every running-time claim. Lifting the
counts to ring-generic weights would avoid vacuity but is not what the paper proves (2.1).
`SlpIntWithin_trivial` (binary expansion) is listed as a sanity obligation of batch 1 so that the
reviewers can see the issue in Lean.

**Finite inputs** (defect fix of 2026-12-29, after review B of `thm:tandon-width`). A model reads
an input only through a standard binary encoding of length polynomially related to `size`, as the
paper's conventions say ("the objects that a statement gives … form the input, in a binary
encoding"). An input whose relevant data is not determined by such an encoding, or not required to
be computable within the stated time, makes a T statement false in every honest model (and its
dependents vacuous): review B's family had input type `ℕ`, a structure `k x` (`k` uncomputable)
with bounded parameters and a constant evaluator, and `Z = 1 + k x`. Every input of a T statement
therefore has one of two forms (docstring of `TimeModel`):

* (a) a value of a concrete finitary type (numbers, `Fin n`, lists, finsets, functions on finite
  types, graphs with decidable adjacency, structures of these). The only infinite data in such
  types are the constraint functions of `OrderConstraint` (all integer assignments, §3.2). Where
  the box of a scope does not realise every order type, the values at the other order types are
  irrelevant to `Z` and absent from the encoding; statements then quantify over *canonical*
  instances only (`OrderInst.Canonical`: value `0` there), which are determined by their encoding.
  `OrderInst.canon` gives every instance a canonical version with the same encoding, class and
  `Z` (`encLen_canon`, `InClass_canon`, `Z_canon`), so nothing is lost. (`OrderCspData` needs no
  restriction: its box `{0, …, n-1}^{S_c}` realises every order type of a scope.)
* (b) a binary word (`Word`), when the paper says that an object is "given by a description". The
  described instance is a function of the word; the data that the description lists (its
  *skeleton*, a value of a concrete type as in (a)) must be computable from the word within the
  stated polynomial bound (`descProblem skel`), and the constraint values by an evaluator within
  the stated bound. Description families carry a promise set `dom : Set Word`.

Audit (every T statement and `TandonHyp`, Defs, Batch 1, Batch 2, TandonWidth):

| Statement | Input | Defect | Fix |
|---|---|---|---|
| `TandonHyp` = `ThmTandon` | `OrderInst ℚ` | values off the realised order types not encoded | `I.Canonical` added to the family |
| `LemPolynomialValues` | `OrderInst ℚ[X]` | same | `I.Canonical` added to the family |
| `LemNetworkTime` | abstract `NetDescs.Inp`, `σ`, `K` arbitrary functions | structure and modulus not computable | `Inp := Word`, `dom`, size `= |x|`; skeleton `(K x, σ x)` within `2^β a (p+1)^a` |
| `ThmTandonWidthT` | abstract `WideDescs.Inp`, `inst` arbitrary | structure not computable (review B) | `Inp := Word`, `dom`, size `= |x|`; skeleton `WideDescs.skel` (canonical order part, `adom`, scopes, `q_c`) within `K' (n0+L+1)^c` |
| `LemSizeCostGammaTime`, `LemSparsification`, `PropDense` and the T statements of batch 2 | concrete finitary types | none | text unchanged; those using `TandonHyp`/`ThmTandonWidthT` must be re-reviewed against the changed hypotheses |

Sanity: `Batch2Sanity` (review B's family no longer typechecks as `WideDescs`; on words, its
skeleton determines `k`), `Batch1Sanity` (the same for `NetDescs`; the canonical-version lemmas).

### 2.4 Proposed tiers

Each environment gets one or more formal statements of the following kinds.

* **M (mathematics).** Pure statements (identities, bijections, counting, exponent inequalities),
  stated exactly.
* **R (reduction correctness).** For an algorithmic statement: the paper's construction defined
  explicitly in Lean (instances, coefficients, evaluation points, post-processing such as
  interpolation, rounding or `mod 2^H`), the identity "target = post-processing of the partition
  functions of the generated instances", membership of the generated instances in the class of
  the called theorem (`OrderInst.InClass B' C'`, encoding length `≤ n0'^{c'}`, `n0' + r' ≤ K S`, or
  the class of `thm:engine`/`lem:network`), the number of calls, and the exponent arithmetic
  (number of calls times the called bound is `2^{O(E)}`). The construction is part of the frozen
  statement, so reviewers check that it is the paper's; it is not existentially quantified
  (an existential would again allow hard-coding). What R does not cover: that the construction and
  the bookkeeping run in polynomial time.
* **T (time).** The paper's claim as a `Prop` against an arbitrary `M : TimeModel`, with
  `TandonHyp M` (and, from batch 5, the Appendix A reductions) as hypotheses. In this model T
  statements are *stated and frozen but not proved*: proving them needs closure laws of `M`
  (polynomial-time constructions, sums of many calls, rational arithmetic) that only a machine
  model supplies. They become provable when a machine model instantiates `TimeModel`.
* **O (operations).** Ring-oracle statements in `slp`: `thm:engine`, and the operation form of
  `lem:network` (operations of `thm:engine` plus one oracle evaluation per constraint value).

If the coordinator prefers, T can be dropped from the batch plan without affecting M, R and O.

### 2.5 Integer outputs and inputs

* Counts are `ℕ`/`ℤ`; polynomials are `Polynomial ℚ`/`MvPolynomial (Fin t) ℚ` in M and R; in T
  a polynomial is output as its coefficient list (`List ℚ`, exponents `0..deg` in the order of the
  paper, mixed radix for several variables as in `RingCSPSpecCosts`).
* Integers that index the output (`s`, `h`, `i`, `j`, `a`, `b`, `a_1..a_r`) are part of the input,
  in binary (T); in M and R they are universally quantified.
* Rationals in instances are `ℚ`; binary lengths use `ratBits` (`Defs.lean` §D).
* Encoding lengths (`size`) are explicit functions polynomially equivalent to a binary encoding
  (e.g. `OrderInst.encLen` writes every further constraint as a table on its box). Since every
  hypothesis is "length `≤ P^c` for some `c`", any polynomially equivalent choice gives the same
  statement.

### 2.6 Space: out of scope

As in G1 Part A, no space bound is stated in this model. The following clauses are out of scope
and recorded as such in each statement file header: "space `L^{O(1)}`" of `thm:engine`;
"polynomial space" in `thm:tandon`, `thm:components`, `cor:components-csp`, `cor:tutte`,
`thm:components-clauses`, `lem:vertex-encoding`, `cor:connected-sets`, `cor:sigma-rho`,
`cor:class-counts`, `cor:connected-partitions`, `thm:steiner-forest`,
`cor:steiner-forest-edges`, `cor:steiner-cost-values`, `cor:oct`, `cor:connected-separators`,
`cor:connected-local`, `cor:connected-H-free`, `cor:sigma-rho-dense`, `lem:polynomial-values`,
`thm:order-csp`, `cor:fas`, `cor:successive-orderings`, `cor:partitions`, `cor:all-multicuts`,
`cor:multicuts`, `cor:edge-multiway-cuts`, `thm:directed`, `cor:directed-clauses`, `cor:dfvs`,
`thm:strong-sets`, `cor:rooted-sets`, `cor:directed-counts`, `cor:directed-colourings`,
`cor:directed-multiway-cuts`, `cor:modes`, `thm:arc-sets`; "space `(n0+L)^{O(1)}`" or
"`(S+L)^{O(1)}`" in `thm:tandon-width`, `cor:components-width`, `cor:directed-width`,
`lem:vertex-encoding`(iii); "space `poly(p)`" in `lem:network`; (F3) and (R3) of
`enc:reduction-fixed` and `enc:reduction` (space and time per pair). The bit-operation counts of
`lem:sparsification`(iv) and the time clauses inside `lem:size-cost`(i), `enc:codes` and
`enc:checkprog` are T-type and handled as in 2.4.

## 3. Representations

### 3.1 Ring CSPs

* General instances: `RingCSPSpec.Shape` + `RingCSPSpec.Fns` (`PaperII.Inst R`), `RingCSPSpec.partitionFn`.
  Variables `Fin n`, domain of `x` is `Fin (dom x)` with `dom x ≥ 1`; empty domains are handled by
  the paper's reduction (Preliminaries) and need no representation.
* Boolean instances (sections 3 to 6): `BoolInst R` with assignments `Fin nX → Bool` and
  `BoolConstraint` (scope `Finset`, function of `scope → Bool`); total width = sum of scope sizes.
  A bridge `BoolInst.toInst` (to `Shape` with `dom = 2`) and `Z` equality is an obligation of the
  first batch that calls `thm:engine`.
* Clauses (`Clause`): two literals with polarities, repetition allowed.
* Instances over `ℚ[z]`, `ℚ[y_1..y_t]`, `ℤ/2^Kℤ`: the same structures with `R` varied.

### 3.2 Order-invariant constraints, comparisons, `thm:tandon`

* `SameOrderType`, `OrderInvariant` on integer assignments `ι → ℤ`; constraint functions are
  defined on *all* integer assignments of the scope. This loses nothing: an order-invariant
  function on a finite box extends to an order-invariant function on `ℤ^ι` (value of any box
  point of the same order type, `0` if none); `lem:surjections` and `thm:order-csp` need exactly
  this form. The extension by `0` is the *canonical* one (`OrderInst.Canonical`, `canon`); T
  statements on `OrderInst` inputs quantify over canonical instances (§2.3, finite inputs).
* `Comparison` (strict flag) with `holds`; `OrderConstraint` bundles invariance.
* `OrderInst R`: `n0` integer variables with intervals `{lo x..hi x}` (possibly empty), `cmp` (a
  list, `m0` its length), `further` (`r` its length); `Z` sums over `Fintype.piFinset` of the
  boxes. `InClass B C`: `hi x ≤ n0^C`, scopes of size `≤ B`.
* `TandonHyp M` (both time bounds, on canonical instances; the space clause is out of scope).

### 3.3 Wide constraints, determined variables, circuits

`WideInst` = `OrderInst ℚ` + auxiliary variables `Fin na` with domains `Fin (adom y)` + wide
constraints (integer variables of a wide scope must have domain `{0,1}`: `WellFormed`).
`Determined` is the paper's definition verbatim; `totalWidth` uses real `log₂`. Circuit
constraints (`rem:comparison-circuits`, used in remarks and in proofs only) are `CGate` lists
evaluated left to right, value `q1`/`q0` at the last gate. The quantity `μ` of
`rem:not-determined` is not needed by any of the 83 statements.

### 3.4 Graphs

* Simple graphs: Mathlib `SimpleGraph (Fin n)` with decidable adjacency; `m` is
  `edgeFinset.card`.
* Graphs with loops and parallel edges (`cor:tutte`, `cor:steiner-forest-edges`,
  `cor:all-multicuts`, `cor:edge-multiway-cuts`, `prop:dense`): `Multigraph n`, an edge list;
  `k(A)` for `A : Finset (Fin m)` is the number of components of the simple graph of the edges of
  `A` (loops dropped), which equals the number of components of `(V, A)`.
* Directed graphs without parallel arcs: Mathlib `Digraph (Fin n)` (loops allowed). With
  parallel arcs (`cor:directed-colourings`, `thm:arc-sets`): `DiMultigraph n`, an arc list;
  "no parallel arcs" is `arcs.Nodup`.
* Induced subgraphs: `G.induce U`; `kInd G U = Nat.card (G.induce U).ConnectedComponent`
  (`0` for `U = ∅`, as in the paper). Directed properties of `H[U]` (`AcyclicOn`, `CyclicOn`,
  `StrongOn`, `RootedOn`, `SeparatedOn`) use `Relation.ReflTransGen`/`TransGen` of the restricted
  adjacency `adjIn`; a loop is a directed cycle.
* Section-local notions (`e(U)`, `∂(U)`, dominating sets, `d_U(v)`, connecting `D`,
  multicuts, st-numberings, bad vertices, `Ω_D`, `A_H`, dichromatic number, mode selections,
  the objects of Appendix A) are defined in the statement file of their batch, not in `Defs`.

### 3.5 Costs, sizes, component RCSP instances, Tutte

* Costs: `κ : α → ℕ` with `CostsBounded κ n C` (`κ v ≤ n^C`) and `costOf κ U`. `C` is fixed per
  statement (constants may depend on it).
* `ComponentRCSPInstance t`: a `BoolInst ℚ` (constraints of arity `≤ B`: `Arity B`), clauses, graphs
  `G i : SimpleGraph (Fin (nv i))` and vertex variables `var i v`; `n, m, S`; `kSel φ i`;
  the component polynomial `P ∈ MvPolynomial (Fin t) ℚ`.
* `multiTutte G q ω` and `tutte G ∈ ℤ[x, y]` (natural-number exponents, which are nonnegative).

## 4. Map of the 83 environments

Kinds: **M** pure mathematics; **A** algorithmic (formal targets R and T, see 2.4); **A-ops**
operations over rings (target O). Tandon: **yes** if the statement depends on `thm:tandon`
(T-target takes `TandonHyp`); **TW** if some bound depends on `thm:tandon-width`, hence on
`enc:reduction(-fixed)` and Appendix A (sec. 7 intro lists these bounds). Shared definitions refer
to `Defs.lean` sections. Dependencies are the earlier results used in the proof (direct only).

| # | Label | Description | Kind | Defs | Depends on | Tandon | Batch |
|---|---|---|---|---|---|---|---|
| 1 | thm:engine | Ring CSP partition function with `2^{O(L/√log(2+L/B_w))}` operations | A-ops | B, C | G1 `thm_rcsp_sqrt` | no | 1 |
| 2 | thm:tandon | Tandon: order-invariant instances in time `2^{O(τ̂(n0+r))}`, `2^{O(τ(n0+m0+r))}` | A (hypothesis `TandonHyp`) | B, D | (App. A via thm:tandon-width) | hypothesis | 1 |
| 3 | lem:size-cost | Sizes/costs by interpolation over `I[j,j']` | M (+ time of `γ`, T) | C | none | no | 1 |
| 23 | lem:surjections | Binomial inversion between `Z(I^{(q)})` and surjection sums | M | D | none | no | 1 |
| 31 | lem:reciprocity | Order polynomials of digraphs at `-1` | M | F | none | no | 1 |
| 42 | lem:wide-exponents | `E_w`, `E'_w` bounds by `τ̂`, `τ` | M | A | none | no | 1 |
| 49 | lem:truncation | Truncated equality tests, error `≤ 1/16` | M | none | none | no | 1 |
| 48 | lem:network | Boolean variables in two scopes over `ℤ/2^Kℤ` | A-ops (+T) | B, C | thm:engine | no | 1 |
| 7 | lem:sparsification | Disjoint sparsification of k-CNFs (imported from OpenAI2026ETH) | M (i)-(iii), A (iv) | C | external; G1 port `External/FormalMathEth` may supply it | no | 1 |
| 22 | lem:polynomial-values | `thm:tandon` with values in `ℚ[z]` | A | D | thm:tandon | yes | 1 |
| 4 | thm:components | Component polynomial `P_I` in time `2^{O(τ̂(S)+tℓ(S))}` and `2^{O(τ(S+|C∨|+m)+tℓ(S))}` | A | A-D, F, G | thm:tandon, lem:size-cost | yes | 2 |
| 5 | cor:components-csp | `Σ y^{k(φ)} Π f_c` for selected edges | A | C, F | thm:components | yes | 2 |
| 6 | cor:tutte | Multivariate Tutte and Tutte coefficients in `2^{O(τ(n+m))}` | A | F, G | thm:components, cor:components-csp | yes | 2 |
| 8 | thm:components-clauses | Component polynomial with bounded 0/1 constraints, `ψ_k` | A | A, C, G | thm:components, lem:sparsification, cor:components-width | yes, TW | 2 |
| 24 | thm:order-csp | Surjection sums with comparisons and order-invariant constraints | A | D | lem:polynomial-values, lem:surjections | yes | 2 |
| 32 | thm:directed | Selected directed subgraphs, five properties | A | F, G | thm:tandon, thm:components, lem:reciprocity | yes | 2 |
| 33 | cor:directed-clauses | thm:directed with bounded 0/1 constraints | A | F, G | thm:components-clauses, thm:directed, cor:directed-width | yes, TW | 2 |
| 50 | prop:dense | Tutte at `(x-1)(y-1)=2` in `2^{o(n)}` gives max cuts in `2^{o(n)}` | A (T only; R: the interpolation identity) | F, G | none (pure reduction) | no | 2 |
| 9 | lem:vertex-encoding | Vertex encodings: `Φ_I(s,h,a)` in three regimes | A | A-D, G | lem:size-cost, thm:components, thm:components-clauses, cor:components-width | yes, TW | 2 |
| 10 | cor:connected-sets | Connected sets by size, cost, hitting `F`, domination, cover; by `e(U)`, `∂(U)` | A | F, G | lem:vertex-encoding, lem:wide-exponents, cor:components-width | yes, TW | 3 |
| 11 | cor:sigma-rho | Connected `(σ,ρ)`-sets | A | F, G | lem:vertex-encoding, lem:wide-exponents | yes, TW | 3 |
| 12 | cor:class-counts | Connected sets with class counts | A | F, G | thm:components, lem:vertex-encoding, cor:sigma-rho | yes | 3 |
| 13 | cor:connected-partitions | Connected `r`-partitions; with `j` crossing edges | A | F | thm:components, lem:vertex-encoding, lem:wide-exponents | yes, TW | 3 |
| 14 | thm:steiner-forest | Vertex sets connecting `D` by cost | A | F, G | lem:vertex-encoding | yes | 3 |
| 15 | cor:steiner-forest-edges | Edge sets connecting `D` by cost | A | F, G | thm:components, thm:steiner-forest | yes | 3 |
| 16 | cor:steiner-cost-values | Counts with `k(G_i[U]) = a_i`; (ii) min-cost tree formula | A (i), M (ii) | F, G | lem:vertex-encoding | yes | 3 |
| 17 | cor:oct | Odd cycle transversals (plain, independent, connected) | A | F, G | thm:components, cor:components-csp, lem:vertex-encoding | yes | 3 |
| 18 | cor:connected-separators | Separators with `a` and `b` components; multiway cuts | A | F, G | lem:vertex-encoding, lem:wide-exponents | yes | 3 |
| 19 | cor:connected-local | Connected sets respecting bounded conditions | A | F, G | lem:vertex-encoding, cor:connected-sets | yes, TW | 3 |
| 20 | cor:connected-H-free | Connected sets without small (induced) subgraphs | A | F, G | cor:connected-local | yes, TW | 3 |
| 21 | cor:sigma-rho-dense | Connected `(σ,ρ)`-sets with `d^D_U` | A | F, G | lem:vertex-encoding, cor:sigma-rho | yes, TW | 3 |
| 25 | cor:fas | Linear orders by backward-arc cost with precedences | A | F, G | thm:order-csp | yes | 4 |
| 26 | cor:successive-orderings | Orders with `k` bad vertices; st-numberings | A | F | thm:order-csp | yes | 4 |
| 27 | cor:partitions | Partitions by cost; min cuts with terminals/pairs; connected blocks | A | F, G | lem:polynomial-values, lem:surjections, thm:order-csp | yes | 4 |
| 28 | cor:all-multicuts | Edge sets with `c` components separating `D` and `T` | A | F, G | lem:polynomial-values | yes | 4 |
| 29 | cor:multicuts | Minimum multicuts and their number | A | F, G | cor:all-multicuts | yes | 4 |
| 30 | cor:edge-multiway-cuts | Edge multiway cuts by size and cost | A | F, G | thm:tandon, lem:surjections, cor:partitions, cor:all-multicuts | yes | 4 |
| 34 | cor:dfvs | Directed feedback vertex sets by size and cost | A | F, G | lem:size-cost, thm:directed | yes | 4 |
| 35 | thm:strong-sets | Strongly connected / cyclic induced subgraphs | A | F, G | lem:size-cost, thm:directed | yes | 4 |
| 36 | cor:rooted-sets | Sets reachable from a root | A | F, G | thm:directed, thm:strong-sets | yes | 4 |
| 37 | cor:directed-counts | Directed cuts, connected/independent DFVS, acyclic colourings | A | F, G | lem:size-cost, cor:partitions, thm:directed | yes | 4 |
| 38 | cor:directed-colourings | `A_H`, dichromatic number, strongly connected partitions | A | F | cor:tutte, cor:partitions, lem:reciprocity, thm:directed, cor:directed-counts | yes | 4 |
| 39 | cor:directed-multiway-cuts | Directed multiway cuts, `2^{O(τ̂(n⌈log p⌉))}` | A | F, G | lem:size-cost, thm:directed, cor:directed-counts | yes | 5 |
| 40 | cor:modes | Mode selections with conditional precedences | A | D, G | lem:size-cost, lem:surjections, thm:directed, (cor:directed-width only for a later remark) | yes | 5 |
| 41 | thm:arc-sets | Acyclic / strong / rooted / separating arc sets | A | F, G | lem:size-cost, thm:directed | yes | 5 |
| 43 | thm:tandon-width | Order constraints plus wide constraints, `2^{O(E_w)}`, `2^{O(E'_w)}` | A | A, D, E | thm:engine, lem:wide-exponents, lem:network, lem:truncation, enc:reduction-fixed, enc:reduction | no (App. A) | 5 |
| 44 | cor:components-width | Component polynomial with wide constraints | A | A, E, G | thm:components (construction), thm:tandon-width | TW | 5 |
| 45 | cor:directed-width | Selected directed subgraphs with wide constraints | A | A, E, F, G | thm:directed (construction), thm:tandon-width, cor:components-width | TW | 5 |
| 46 | enc:reduction-fixed | Ring CSP reduction, fixed graph: rounding identity (F1)-(F3) | M (identity, parameters) + T (F3) | D, C | Part F lemmas (#51-#67), lem:network | no | 5 |
| 47 | enc:reduction | Ring CSP reduction, general route: identity mod `2^{H+1}`, (R1)-(R3) | M + T (R3) | D, C | Part G lemmas (#68-#83), lem:network | no | 5 |
| 51 | enc:keys | Normal form `I_1` with keys and tie ranks | M | D | lem:truncation (notation) | no | 6 |
| 52 | enc:codes | Codes of grade `ρ` expand `Δ_ρ`; sizes; field polynomials found in `2^{O(w)}` | M (+T) | none | lem:truncation | no | 6 |
| 53 | enc:trunc-codes | Truncation with codes: denominators, counts | M | none | lem:truncation, enc:codes | no | 6 |
| 54 | enc:centroids | Centroids of subtrees | M | none | none | no | 6 |
| 55 | enc:exposure | Exposure of the tree: pieces, sizes, names | M | none | enc:centroids | no | 6 |
| 56 | enc:assembly-fixed | Assembly data exist iff spanning tree and agreeing exterior data | M | none | enc:exposure | no | 6 |
| 57 | enc:counting | Counting lemma `Z(Q_o^A) = Σ_x A(y(x))` | M | C | none | no | 6 |
| 58 | enc:determined | Adding determined fields keeps the count | M | C | enc:counting | no | 6 |
| 59 | enc:messages | Message variables: domain sizes | M | none | enc:exposure | no | 6 |
| 60 | enc:kruskal | Kruskal tree tests | M | F | none | no | 6 |
| 61 | enc:count | Count of extensions `2^{F(f,T*)}` | M | D | enc:keys, enc:kruskal | no | 6 |
| 62 | enc:record-fixed | Record identity of a copy graph | M | D | enc:keys, enc:trunc-codes, enc:kruskal, enc:count | no | 7 |
| 63 | enc:rounding-fixed | Rounding identity, fixed graph | M | D | lem:truncation, enc:codes, enc:trunc-codes, enc:exposure, enc:assembly-fixed, enc:determined, enc:kruskal | no | 7 |
| 64 | enc:tree-part | Tree part of local systems | M | none | enc:exposure, enc:assembly-fixed | no | 7 |
| 65 | enc:bijection-fixed | `N_{σ,E}(A) = Σ_o Z(Q_o^A)`, fixed graph | M | C | enc:exposure, enc:assembly-fixed, enc:counting, enc:determined, enc:tree-part | no | 7 |
| 66 | enc:payload-fixed | Payload per cell `O(ℓ^3)` bits | M | none | enc:codes, enc:assembly-fixed | no | 7 |
| 67 | enc:parameters-fixed | Parameters of `Q_o` (fixed graph) for `lem:network` | M | A, C | lem:network, enc:keys, enc:exposure, enc:assembly-fixed, enc:counting, enc:messages, enc:record-fixed, enc:rounding-fixed, enc:bijection-fixed, enc:payload-fixed | no | 7 |
| 68 | enc:strip | Strip branches partition the assignments | M | D | enc:keys | no | 7 |
| 69 | enc:scan-exact | Exactness of the scan | M | D | enc:record-fixed, enc:locality | no | 7 |
| 70 | enc:record-identity | Record identity (general route) | M | D | enc:keys, enc:record-fixed, enc:strip, enc:scan-exact | no | 7 |
| 71 | enc:locality | Locality and sizes (balls, colours, widths) | M | A | enc:keys, enc:rounding-fixed, enc:strip, enc:scan-exact | no | 7 |
| 72 | enc:checkprog | Check programs: decision procedures and their transcripts' size | M (+T) | none | enc:scan-exact, enc:record-identity, enc:locality | no | 7 |
| 73 | enc:rows | Greedy rows by potential `Φ_rw` | M | none | enc:strip, enc:locality, enc:trial-sum | no | 8 |
| 74 | enc:marks | Inclusion-exclusion over mark sets | M | none | none | no | 8 |
| 75 | enc:parity | Parity expansion | M | none | none | no | 8 |
| 76 | enc:transcript | Transcripts count outputs of check programs | M | none | enc:checkprog, enc:rows, enc:parity | no | 8 |
| 77 | enc:final-sum | Rounding identity (general route) mod `2^{H'+1}` | M | D | lem:truncation, enc:codes, enc:trunc-codes, enc:kruskal, enc:locality, enc:rows, enc:marks, enc:parity, enc:transcript | no | 8 |
| 78 | enc:trial-sum | Trial counts | M | D | lem:truncation, enc:strip, enc:checkprog, enc:rows, enc:marks, enc:final-sum, enc:paths | no | 8 |
| 79 | enc:paths | Prepared arrays | M | none | enc:trunc-codes, enc:messages, enc:scan-exact, enc:locality, enc:checkprog, enc:final-sum | no | 8 |
| 80 | enc:assembly | Weighted assembly | M | none | enc:assembly-fixed, enc:locality, enc:trial-sum, enc:paths | no | 8 |
| 81 | enc:payload | Payload cap `W_G = 2^{c_W λ^3}` | M | A | enc:codes, enc:strip, enc:locality, enc:rows, enc:transcript, enc:final-sum, enc:paths, enc:assembly | no | 8 |
| 82 | enc:bijection | `N_{σ,E}(A) = Σ_o Z(Q_o^A)`, general route | M | C | enc:codes, enc:exposure, enc:assembly-fixed, enc:counting, enc:determined, enc:tree-part, enc:bijection-fixed, enc:scan-exact, enc:locality, enc:parity, enc:trial-sum, enc:paths, enc:assembly, enc:payload | no | 8 |
| 83 | enc:parameters | Parameters of `Q_o` (general route) for `lem:network` | M | A, C | lem:network, enc:codes, enc:counting, enc:messages, enc:strip, enc:record-identity, enc:locality, enc:rows, enc:final-sum, enc:trial-sum, enc:paths, enc:assembly, enc:payload, enc:bijection | no | 8 |

Dependencies were extracted from the `\cref`s in each proof and pruned by hand (references in
remarks that follow a proof were removed); the batch workers re-check them against the proofs.
Several Appendix A forward references (`enc:scan-exact` to `enc:locality`, `enc:rows` to
`enc:trial-sum`) stay inside one batch.

## 5. Batch plan

| Batch | Environments | Notes |
|---|---|---|
| 1 Foundations (10) | 1, 2, 3, 23, 31, 42, 49, 48, 7, 22 | bridge `slp`/`ComputesWithin`, `thm:engine` from G1; `TandonHyp` reviewed as a statement; sanity `SlpIntWithin_trivial` |
| 2 Core theorems (9) | 4, 5, 6, 8, 24, 32, 33, 50, 9 | decides tiers R/T in practice; TW bounds of 8, 33, 9 stated, proved after batch 5 |
| 3 Connected sets (12) | 10-21 | section 4 |
| 4 Orders and directed (11) | 25-30, 34-38 | sections 5 and 6 |
| 5 Directed rest and wide constraints (8) | 39, 40, 41, 43, 44, 45, 46, 47 (+ revisit TW bounds) | 46, 47 are hypotheses for 43 until batches 6 to 8 |
| 6 Appendix A, normal form and tools (11) | 51-61 | |
| 7 Appendix A, Part F and start of Part G (11) | 62-72 | |
| 8 Appendix A, rest of Part G (11) | 73-83 | discharges 46, 47, hence 43 and `TandonHyp`'s use through `thm:tandon` = 43 at `ε = 1/2`, `L = 0` (only once a machine model exists, as both are T-type) |

Total: 10 + 9 + 12 + 11 + 8 + 11 + 11 + 11 = 83.

## 6. Faithfulness risks to watch in review

* Vacuity of non-uniform models for running time (2.3); T statements unprovable without a machine
  model; R statements fix the construction, so reviewers must compare it with the paper.
* Finite inputs (2.3): every input of a T statement must be determined by a finite encoding that
  the model reads, and data "given by a description" must be computable from the word (skeleton
  and evaluator hypotheses); reviewers check this for every new problem type.
* `TandonHyp` reads Tandon's theorem through the paper's `thm:tandon` (rationals, intervals,
  comparisons, bounded-arity order-invariant constraints), not through Tandon's own statement and
  its readings (a), (b).
* Encoding lengths are explicit polynomial-equivalent choices (2.5).
* Constraint functions on all integer assignments (3.2).
* `prop:dense` quantifies over algorithms (hypothesis "an algorithm computes `T(G;x,y)` in time
  `2^{o(n)} m^{O(1)}`"): only meaningful in a machine model; its R part is the interpolation
  identity behind the reduction.
* `lem:sparsification` is imported mathematics (OpenAI2026ETH); the G1 port of the counting
  sparsification (`External/FormalMathEth`) should be checked for an exact match before reuse.
* Appendix A statements rely on many local definitions (local systems, codes, strips, records);
  each batch file must define them exactly as the appendix does, and batches 6 to 8 are the
  largest risk in effort.
