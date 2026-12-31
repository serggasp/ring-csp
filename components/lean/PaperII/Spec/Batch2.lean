/-
Paper II (`../paper/main.tex`, statements unchanged since): draft
statements of batch 2.

Statements only (`def … : Prop`) and the constructions they mention; no proofs. Tiers as in
`../../DESIGN.md` §2.4 and `Batch1.lean`:
* **M** pure mathematics, stated exactly;
* **R** reduction correctness: the paper's construction is defined explicitly (never existentially)
  and the statement asserts the identities, class membership, sizes and the number of calls;
* **T** running time against an abstract `TimeModel` (stated and frozen, not to be proved until a
  machine model instantiates `TimeModel`).

Environments of batch 2 and their statements.

| Label | Statements | Tier | Hypotheses of the T statement |
|---|---|---|---|
| thm:components | `ThmComponentsR`, `ThmComponents` | R, T | `TandonHyp` |
| cor:components-csp | `CorComponentsCspCompressR`, `CorComponentsCspR`, `CorComponentsCsp` | R, R, T | `TandonHyp` |
| cor:tutte | `CorTutteR`, `CorTutte` | R, T | `TandonHyp` |
| thm:components-clauses | `ClausesParamM`, `ThmComponentsClausesR`, `ThmComponentsClauses` | M, R, T | `TandonHyp`, `ThmTandonWidthT` |
| thm:order-csp | `ThmOrderCspR`, `ThmOrderCsp` | R, T | `TandonHyp` |
| thm:directed | `ThmDirectedR`, `ThmDirected` | R, T | `TandonHyp` |
| cor:directed-clauses | `CorDirectedClausesR`, `CorDirectedClauses` | R, T | `TandonHyp`, `ThmTandonWidthT` |
| prop:dense | `PropDensePottsM`, `PropDenseTutteM`, `PropDenseR`, `PropDense` | M, M, R, T | an algorithm for `T(G;x,y)` (the proposition's own hypothesis) |
| lem:vertex-encoding (i), (ii) | `LemVertexEncodingR`, `LemVertexEncodingI`, `LemVertexEncodingII2`, `LemVertexEncodingII3` | R, T | `TandonHyp`; (ii) for `k ≥ 3` also `ThmTandonWidthT` |

`lem:vertex-encoding` (iii) is **not stated here**: its data are those of `cor:components-width`
(instances with non-Boolean auxiliary variables, determined, given by descriptions), which batch 5
defines; it should be stated with batch 5.

`ThmTandonWidthT` (file `TandonWidth.lean`) is a draft name for `thm:tandon-width` (batch 5).
`thm:components-clauses` and `cor:directed-clauses` use `thm:tandon-width` through
`cor:components-width` and `cor:directed-width` (batch 5); their T statements, and the T statement
of `lem:vertex-encoding` (ii) for `k ≥ 3`, take `ThmTandonWidthT M` as a hypothesis.
`lem:sparsification` is not a hypothesis: it is a statement of batch 1 (`LemSparsification`), cited
by the paper as a result.

Deviations common to all statements of this file (each docstring lists its own).
1. Space bounds ("polynomial space") are out of scope (DESIGN.md §2.6).
2. `O(·)` and `poly(·)` are read with constants chosen after the fixed parameters (`B`, `C`, `k`)
   and the encoding exponent `c`, and before everything else (DESIGN.md §2.2); `2^{O(E)}` time is
   `TimeModel.WithinExp` (`2^{K(E+1)}`).
3. Sets of constraints, clauses, edges and families are lists (repetition allowed).
4. Encoding lengths are explicit (`ComponentRCSPInstance.encLen` and the like), polynomially equivalent to a
   binary encoding (DESIGN.md §2.5). Polynomials are output as coefficient lists: one variable by
   `Batch1.PolyValues.coeffList`, several variables by `mvCoeffList` (mixed radix, degree bound
   `n_i` in `y_i`).
5. The R statements fix the paper's constructions; where the paper first simplifies the input
   (deleting constraints with empty scope, graphs without vertices, …), the construction does what
   is needed for the stated identities and bounds, and each docstring says how it differs.
6. Finite inputs (DESIGN.md §2.3, defect fix of 2026-12-29). Every input of a T statement here is a
   finite object of a concrete type (component RCSP instances, graphs with decidable adjacency, edge lists,
   Boolean constraints as functions on finite types, integers). The only infinite data are the
   constraint functions of `OrderCspData` (on all integer assignments, as in the paper); they are
   determined by their tables on the box `{0, …, n-1}^{S_c}`, since a scope has at most `n`
   variables and so every order type of it is realised there. No statement text of this file was
   changed by the fix, but the hypotheses `TandonHyp` (canonical instances only) and
   `ThmTandonWidthT` (descriptions are words with a computable skeleton) changed meaning, so every
   T statement here must be re-reviewed against them.
-/
import PaperII.Spec.Batch1
import PaperII.Spec.TandonWidth

namespace PaperII.Batch2

open RingCSPSpec PaperII.Batch1

/-! ## Generic helpers -/

/-- The comparison matrix `u, v ↦ 1[a(u) < a(v)]` of an integer assignment `a` of the scope `s`,
read at variables of `Fin n` (`false` if `u` or `v` is outside `s`). -/
def ltOn {n : ℕ} (s : Finset (Fin n)) (a : s → ℤ) (u v : Fin n) : Bool :=
  if h : u ∈ s ∧ v ∈ s then decide (a ⟨u, h.1⟩ < a ⟨v, h.2⟩) else false

/-- Equality read off a comparison matrix. -/
def eqOn {n : ℕ} (lt : Fin n → Fin n → Bool) (u v : Fin n) : Bool := !lt u v && !lt v u

/-- An order-invariant constraint on the scope `s` whose value is a function `g` of the comparison
matrix of the assignment (`ltOn`); order invariance holds by construction. Every constraint of the
constructions below is of this form. -/
def ocOfLt {n : ℕ} {R : Type} (s : Finset (Fin n)) (g : (Fin n → Fin n → Bool) → R) :
    OrderConstraint n R :=
  ⟨s, fun a => g (ltOn s a), fun a a' h => by
    have : ltOn s a = ltOn s a' := by
      funext u v
      unfold ltOn
      split_ifs with hu
      · exact decide_eq_decide.mpr (h _ _)
      · rfl
    show g (ltOn s a) = g (ltOn s a')
    rw [this]⟩

/-- Exponent vector number `k` in mixed radix `b` (digit `i` has base `b i`, digit `0` lowest). -/
noncomputable def radixExp {t : ℕ} (b : Fin t → ℕ) (k : ℕ) : Fin t →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => k / (∏ j ∈ Finset.univ.filter (· < i), b j) % b i

/-- The output format of a polynomial in `t` variables with degree less than `b i` in variable `i`:
the coefficients of the exponent vectors `0, 1, …, ∏ b i - 1` in mixed radix `b`. -/
noncomputable def mvCoeffList {R : Type} [CommSemiring R] {t : ℕ} (b : Fin t → ℕ)
    (P : MvPolynomial (Fin t) R) : List R :=
  (List.range (∏ i, b i)).map fun k => P.coeff (radixExp b k)

/-- The Lagrange basis polynomial of the node `j` for the nodes `s ⊆ ℕ` (read in `ℚ`). -/
noncomputable def lagBasis (s : Finset ℕ) (j : ℕ) : Polynomial ℚ :=
  Lagrange.basis s (fun k : ℕ => (k : ℚ)) j

/-- Its value at `x`. -/
noncomputable def lagAt (s : Finset ℕ) (j : ℕ) (x : ℚ) : ℚ := (lagBasis s j).eval x

/-- **The interpolation step** of the proofs of `thm:components` and `thm:directed`: the polynomial
in `y_1, …, y_t` of degree at most `b i` in `y_i` with the values `val q` at the grid points
`q ∈ ∏_i [b i + 1]`, by Lagrange interpolation in every variable. -/
noncomputable def mvInterp {t : ℕ} (b : Fin t → ℕ) (val : (Fin t → ℕ) → ℚ) :
    MvPolynomial (Fin t) ℚ :=
  ∑ q ∈ Fintype.piFinset (fun i => Finset.Icc 1 (b i + 1)),
    MvPolynomial.C (val q) *
      ∏ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin t) ℚ)
        (lagBasis (Finset.Icc 1 (b i + 1)) (q i))

/-- The edges `uv` (`u < v`) of a simple graph on `Fin k`, each listed once. -/
def edgeList {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] : List (Fin k × Fin k) :=
  (List.product (List.finRange k) (List.finRange k)).filter fun e => decide (e.1 < e.2 ∧ G.Adj e.1 e.2)

/-- The arcs `(u, v)` of a directed graph on `Fin k` (loops included). -/
def arcList {k : ℕ} (H : Digraph (Fin k)) [DecidableRel H.Adj] : List (Fin k × Fin k) :=
  (List.product (List.finRange k) (List.finRange k)).filter fun e => decide (H.Adj e.1 e.2)

/-- Binary length of a Boolean constraint: its scope and its table of values. -/
def boolConsLen {nX : ℕ} (c : BoolConstraint nX ℚ) : ℕ :=
  c.scope.card * (Nat.size nX + 1) + ∑ b : c.scope → Bool, ratBits (c.f b)

/-- Lift a Boolean constraint to `nX + k` variables (the first `nX` are the old ones). -/
def liftC {nX : ℕ} (k : ℕ) (c : BoolConstraint nX ℚ) : BoolConstraint (nX + k) ℚ :=
  ⟨c.scope.map (Fin.castAddEmb k), fun b => c.f fun x => b ⟨Fin.castAdd k x.1,
    Finset.mem_map_of_mem _ x.2⟩⟩

/-- Lift a clause to `nX + k` variables. -/
def liftCl {nX : ℕ} (k : ℕ) (c : Clause nX) : Clause (nX + k) :=
  ⟨Fin.castAdd k c.x, c.p, Fin.castAdd k c.x', c.p'⟩

/-- A unary Boolean constraint on `x` with value `v1` at `1` and `v0` at `0`. -/
def unaryC {nX : ℕ} (x : Fin nX) (v1 v0 : ℚ) : BoolConstraint nX ℚ :=
  ⟨{x}, fun b => if b ⟨x, Finset.mem_singleton_self x⟩ then v1 else v0⟩

/-! ## Component RCSP instances: encoding and output -/

/-- A binary encoding length of a component RCSP instance (DESIGN.md §2.5): `t`, `|X|`, the constraints as
scopes and tables, the clauses, and every graph as its number of vertices, adjacency matrix and
vertex variables. -/
def ComponentRCSPInstance.encLen {t : ℕ} (D : ComponentRCSPInstance t) : ℕ :=
  t + D.I.nX + (D.I.cons.map boolConsLen).sum + D.clauses.length * (2 * Nat.size D.I.nX + 4) +
    ∑ i, (D.nv i + D.nv i ^ 2 + D.nv i * (Nat.size D.I.nX + 1))

/-- The problem of `thm:components`: given a component RCSP instance, output `P_𝓘` (coefficient list, degree
bound `n_i` in `y_i`). -/
noncomputable def compProblem : Problem where
  Inp := Σ t : ℕ, ComponentRCSPInstance t
  Out := List ℚ
  spec D := mvCoeffList (fun i => D.2.nv i + 1) D.2.P
  size D := ComponentRCSPInstance.encLen D.2

/-! ## thm:components: the instance `𝓘_q` -/

namespace Comp

variable {t : ℕ} (D : ComponentRCSPInstance t)

/-- Number of integer variables of `𝓘_q` before the padding: `x`, `x̄` (`2|X|`), `⊥`, `⊤_i` (`t`),
colour variables (`2n`). -/
def base : ℕ := 2 * D.I.nX + 1 + t + 2 * D.n

/-- `n0` of `𝓘_q`: `base` plus `S` padding variables with domain `{0}` in no constraint. -/
def n0 : ℕ := base D + D.S

/-- The flat index of vertex `v` of `G_i` in `Fin n`. -/
def vflat (i : Fin t) (v : Fin (D.nv i)) : Fin D.n := finSigmaFinEquiv ⟨i, v⟩

/-- The vertex with a given flat index. -/
def vOf (k : Fin D.n) : (i : Fin t) × Fin (D.nv i) := finSigmaFinEquiv.symm k

section idx

variable {N : ℕ} (h : base D ≤ N)

/-- The variable `x` of `𝓘` (index `x`). -/
def ixX (x : Fin D.I.nX) : Fin N := ⟨x, by have := x.isLt; unfold base at h; omega⟩

/-- The variable `x̄` (index `|X| + x`). -/
def ixXb (x : Fin D.I.nX) : Fin N := ⟨D.I.nX + x, by have := x.isLt; unfold base at h; omega⟩

/-- The variable `⊥` (index `2|X|`). -/
def ixBot : Fin N := ⟨2 * D.I.nX, by unfold base at h; omega⟩

/-- The variable `⊤_i`. -/
def ixTop (i : Fin t) : Fin N := ⟨2 * D.I.nX + 1 + i, by have := i.isLt; unfold base at h; omega⟩

/-- The colour variable `σ^{i-}_v`. -/
def ixSm (i : Fin t) (v : Fin (D.nv i)) : Fin N :=
  ⟨2 * D.I.nX + 1 + t + vflat D i v, by have := (vflat D i v).isLt; unfold base at h; omega⟩

/-- The colour variable `σ^{i+}_v`. -/
def ixSp (i : Fin t) (v : Fin (D.nv i)) : Fin N :=
  ⟨2 * D.I.nX + 1 + t + D.n + vflat D i v, by have := (vflat D i v).isLt; unfold base at h; omega⟩

/-- Constraint (i) for a constraint `c` of `𝓘` with nonempty scope: scope `S_c ∪ {⊥}`, value
`f_c` at the values `1[⊥ < x]` of the variables `x ∈ S_c`. -/
def consI (c : BoolConstraint D.I.nX ℚ) : OrderConstraint N ℚ :=
  ocOfLt (c.scope.image (ixX D h) ∪ {ixBot D h})
    fun lt => c.f fun x => lt (ixBot D h) (ixX D h x.1)

/-- The constraints of `𝓘` with empty scope, folded into one constraint on `⊥` with the product of
their values. -/
def constCons : OrderConstraint N ℚ :=
  ocOfLt {ixBot D h}
    fun _ => ((D.I.cons.filter fun c => ¬ c.scope.Nonempty).map fun c => c.f fun _ => false).prod

/-- Constraint (ii): `1[x ≠ x̄]`. -/
def negCons (x : Fin D.I.nX) : OrderConstraint N ℚ :=
  ocOfLt {ixX D h x, ixXb D h x}
    fun lt => if lt (ixX D h x) (ixXb D h x) || lt (ixXb D h x) (ixX D h x) then 1 else 0

/-- Constraint (iv) of vertex `v` of `G_i`: `1` if `x^i_v = ⊥`, `σ^{i-}_v = ⊥`, `σ^{i+}_v = ⊤_i`,
or if `x^i_v ≠ ⊥` and `σ^{i-}_v = σ^{i+}_v`; `0` otherwise. -/
def vertCons (i : Fin t) (v : Fin (D.nv i)) : OrderConstraint N ℚ :=
  ocOfLt {ixX D h (D.var i v), ixBot D h, ixTop D h i, ixSm D h i v, ixSp D h i v}
    fun lt =>
      if (eqOn lt (ixX D h (D.var i v)) (ixBot D h) && eqOn lt (ixSm D h i v) (ixBot D h) &&
            eqOn lt (ixSp D h i v) (ixTop D h i)) ||
          (!eqOn lt (ixX D h (D.var i v)) (ixBot D h) && eqOn lt (ixSm D h i v) (ixSp D h i v))
      then 1 else 0

/-- The further constraints of `𝓘_q`: (i), the folded constant, (ii), (iv). -/
def baseFurther : List (OrderConstraint N ℚ) :=
  (D.I.cons.filter fun c => c.scope.Nonempty).map (consI D h) ++ [constCons D h] ++
    (List.finRange D.I.nX).map (negCons D h) ++
    (List.finRange t).flatMap fun i => (List.finRange (D.nv i)).map (vertCons D h i)

/-- The variable of the literal `(x, p)` (`p = true`: the literal `x`, variable `x`; else `x̄`). -/
def litVar (x : Fin D.I.nX) (p : Bool) : Fin N := if p then ixX D h x else ixXb D h x

/-- Comparison (iii) of a clause: `x' ≤ x''` for the variable `x'` of the negation of its first
literal and the variable `x''` of its second literal. -/
def clauseCmp (cl : Clause D.I.nX) : Comparison N :=
  ⟨litVar D h cl.x (!cl.p), litVar D h cl.x' cl.p', false⟩

/-- Comparisons (v): `σ^{i-}_u ≤ σ^{i+}_v` and `σ^{i-}_v ≤ σ^{i+}_u` for every edge `uv` of `G_i`. -/
def edgeCmps : List (Comparison N) :=
  (List.finRange t).flatMap fun i => haveI := D.dec i
    (edgeList (D.G i)).flatMap fun e =>
      [⟨ixSm D h i e.1, ixSp D h i e.2, false⟩, ⟨ixSm D h i e.2, ixSp D h i e.1, false⟩]

/-- The comparisons of `𝓘_q`: (iii) and (v). -/
def baseCmps : List (Comparison N) := D.clauses.map (clauseCmp D h) ++ edgeCmps D h

end idx

/-- Lower ends of the domains of the first `base` variables: `x, x̄ ∈ {0,1}`, `⊥ ∈ {0}`,
`⊤_i ∈ {q_i + 1}`, `σ^{i-}_v ∈ {0, …, q_i}`, `σ^{i+}_v ∈ {1, …, q_i + 1}`; padding `{0}`. -/
def baseLo (q : Fin t → ℕ) (k : ℕ) : ℕ :=
  if h0 : k ≤ 2 * D.I.nX then 0
  else if hk : k < 2 * D.I.nX + 1 + t then q ⟨k - (2 * D.I.nX + 1), by omega⟩ + 1
  else if k < 2 * D.I.nX + 1 + t + D.n then 0
  else if k < base D then 1
  else 0

/-- Upper ends of the domains (see `baseLo`). -/
def baseHi (q : Fin t → ℕ) (k : ℕ) : ℕ :=
  if h0 : k < 2 * D.I.nX then 1
  else if h1 : k = 2 * D.I.nX then 0
  else if hk : k < 2 * D.I.nX + 1 + t then q ⟨k - (2 * D.I.nX + 1), by omega⟩ + 1
  else if hk' : k < 2 * D.I.nX + 1 + t + D.n then
    q (vOf D ⟨k - (2 * D.I.nX + 1 + t), by omega⟩).1
  else if hk'' : k < base D then
    q (vOf D ⟨k - (2 * D.I.nX + 1 + t + D.n), by unfold base at hk''; omega⟩).1 + 1
  else 0

/-- **The instance `𝓘_q`** of the proof of `thm:components`, for `q = (q_1, …, q_t)`:
integer variables `x` and `x̄` (domain `{0,1}`), `⊥` (`{0}`), `⊤_i` (`{q_i + 1}`), colour variables
`σ^{i-}_v` (`{0, …, q_i}`) and `σ^{i+}_v` (`{1, …, q_i + 1}`), `S` padding variables (`{0}`);
comparisons (iii), (v); further constraints (i) (for the constraints of `𝓘` with nonempty scope),
one constraint on `⊥` with the product of the values of the constraints with empty scope, (ii),
(iv). -/
def inst (q : Fin t → ℕ) : OrderInst ℚ where
  n0 := n0 D
  lo k := baseLo D q k
  hi k := baseHi D q k
  cmp := baseCmps D (Nat.le_add_right _ _)
  further := baseFurther D (Nat.le_add_right _ _)

end Comp

/-- **thm:components**, reduction. Tier **R**. Does not depend on `TandonHyp` (it is the part of
the proof that does not call thm:tandon).

Paper's proof: for `q` with `q_i ∈ [n_i + 1]`, `Z(𝓘_q) = P_𝓘(q_1, …, q_t)`; `𝓘_q` has between `S`
and `5S + t` variables, `|𝒞_∨| + 2m` comparisons and at most `S` further constraints on at most
`max{B+1, 5}` variables each, domains in `{0, …, max_i n_i + 2}` (at most its number of variables)
and an encoding of length `S^{O(1)}`; `P_𝓘` is the interpolation of these values at the
`∏_i (n_i + 1) ≤ 2^{O(t ℓ(S))}` points.

Formal: for fixed `B ≥ 1` and encoding exponent `c` there is `c'` such that for all `t ≥ 1` and
component RCSP instances with arity `≤ B` and `encLen ≤ S^c`: `P_𝓘 = mvInterp n (q ↦ Z(𝓘_q))`; for every grid
point `q`, `Z(𝓘_q) = P_𝓘(q)`, `𝓘_q` is in the class of thm:tandon for `B' = max{B+1, 5}`, `C = 1`,
with `encLen ≤ n0^{c'}`, `n0 = 2|X| + 1 + t + 2n + S`, `m0 = |𝒞_∨| + 2m`, `r ≤ S + 1`; and the
number of grid points is at most `2^{t ℓ(S)}`.

Deviations. (a) The paper deletes the constraints with empty scope (a constant factor); here they
are folded into one constraint on `⊥`, hence `r ≤ S + 1` instead of `≤ S`. (b) The paper deletes the
graphs without vertices (so that `t ≤ n`); here they are kept (for them `q_i = 1`, `⊤_i = 2`, and no
colour variable), so `n0` contains `t`; the term `t ℓ(S)` of the bound pays for this. (c) Clauses
with a literal and its negation are kept (their comparison `x̄ ≤ x̄` or `x ≤ x` always holds). (d)
`t ≥ 1` as in the theorem. -/
def ThmComponentsR : Prop :=
  ∀ B c : ℕ, 1 ≤ B → ∃ c' : ℕ, ∀ (t : ℕ) (D : ComponentRCSPInstance t), 1 ≤ t → D.Arity B →
    ComponentRCSPInstance.encLen D ≤ D.S ^ c →
    D.P = mvInterp D.nv (fun q => (Comp.inst D q).Z) ∧
    (∀ q : Fin t → ℕ, (∀ i, 1 ≤ q i ∧ q i ≤ D.nv i + 1) →
      (Comp.inst D q).Z = MvPolynomial.eval (fun i => (q i : ℚ)) D.P ∧
      (Comp.inst D q).InClass (max (B + 1) 5) 1 ∧
      (Comp.inst D q).encLen ≤ (Comp.inst D q).n0 ^ c' ∧
      (Comp.inst D q).n0 = 2 * D.I.nX + 1 + t + 2 * D.n + D.S ∧
      (Comp.inst D q).m0 = D.clauses.length + 2 * D.m ∧
      (Comp.inst D q).r ≤ D.S + 1) ∧
    ((∏ i, (D.nv i + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (t * ell D.S)

/-- **thm:components** (component polynomial). Tier **T** (stated, not to be proved in this
model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `B ≥ 1` be fixed and `t ≥ 1`, and let a component RCSP instance (def:component-data) have an
encoding of length `S^{O(1)}`. Then `P_𝓘` can be computed in polynomial space, in time
`2^{O(τ̂(S)+tℓ(S))}` and in time `2^{O(τ(S+|𝒞_∨|+m)+tℓ(S))}`."

Formal: `TandonHyp M →` for fixed `B ≥ 1` and `c`, both bounds for `compProblem` on the component
data with `t ≥ 1`, arity `≤ B` and `encLen ≤ S^c`.

Deviations. (a) Space out of scope. (b) Encoding `ComponentRCSPInstance.encLen`; output `mvCoeffList`. -/
def ThmComponents (M : TimeModel) : Prop :=
  TandonHyp M → ∀ B c : ℕ, 1 ≤ B →
    let F : Set compProblem.Inp := {D | 1 ≤ D.1 ∧ D.2.Arity B ∧ ComponentRCSPInstance.encLen D.2 ≤ D.2.S ^ c}
    M.WithinExp compProblem F (fun D => tauHat D.2.S + D.1 * ell D.2.S) ∧
    M.WithinExp compProblem F
      (fun D => tau (D.2.S + D.2.clauses.length + D.2.m) + D.1 * ell D.2.S)

/-! ## cor:components-csp -/

/-- The data of `cor:components-csp`: a Boolean instance, a vertex set `Fin nV`, a list `E` of
edges with ends in it (loops allowed) and a variable `x_e` for every edge. -/
structure SelEdgeData where
  /-- The instance. -/
  I : BoolInst ℚ
  /-- Number of vertices. -/
  nV : ℕ
  /-- The edges. -/
  E : List (Fin nV × Fin nV)
  /-- The variable of each edge. -/
  xe : Fin E.length → Fin I.nX

namespace SelEdgeData

variable (A : SelEdgeData)

/-- `S = L + |V| + |E|`. -/
def S : ℕ := A.I.totalWidth + A.nV + A.E.length

/-- Constraints on at most `B` variables each. -/
def Arity (B : ℕ) : Prop := ∀ c ∈ A.I.cons, c.scope.card ≤ B

/-- `k(φ)`: components of the graph on `V` with the edges `e` with `φ(x_e) = 1`. -/
noncomputable def kSel (φ : Fin A.I.nX → Bool) : ℕ :=
  (Multigraph.mk A.E).k (Finset.univ.filter fun e => φ (A.xe e) = true)

/-- The polynomial `Σ_φ y^{k(φ)} Π_c f_c(φ|_{S_c}) ∈ ℚ[y]` of `cor:components-csp`. -/
noncomputable def poly : Polynomial ℚ :=
  ∑ φ : Fin A.I.nX → Bool, Polynomial.C (A.I.weight φ) * Polynomial.X ^ A.kSel φ

/-- Every variable lies in a scope or is some `x_e` (the paper's "assume that there are none"). -/
def Used : Prop := ∀ x, (∃ c ∈ A.I.cons, x ∈ c.scope) ∨ ∃ e, A.xe e = x

/-- A binary encoding length. -/
def encLen : ℕ :=
  A.I.nX + (A.I.cons.map boolConsLen).sum + A.nV + 1 +
    A.E.length * (2 * Nat.size A.nV + Nat.size A.I.nX + 3)

/-- The variables that lie in a scope or are some `x_e`. -/
def used : Finset (Fin A.I.nX) :=
  (A.I.cons.map (·.scope)).foldr (· ∪ ·) ∅ ∪ Finset.univ.image A.xe

lemma scope_sub_foldr {nX : ℕ} (l : List (BoolConstraint nX ℚ)) {c : BoolConstraint nX ℚ}
    (hc : c ∈ l) : c.scope ⊆ (l.map (·.scope)).foldr (· ∪ ·) ∅ := by
  induction l with
  | nil => cases hc
  | cons d l ih =>
    intro x hx
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hc with rfl | h
    · exact Or.inl hx
    · exact Or.inr (ih h hx)

lemma scope_sub_used {c : BoolConstraint A.I.nX ℚ} (hc : c ∈ A.I.cons) : c.scope ⊆ A.used :=
  fun _ hx => Finset.mem_union_left _ (scope_sub_foldr _ hc hx)

/-- The order isomorphism `Fin |used| ≃o used`. -/
noncomputable def usedIso : Fin A.used.card ≃o {x // x ∈ A.used} := A.used.orderIsoOfFin rfl

/-- **The removal of unused variables** (proof of `cor:components-csp`, first sentence): the
variables of `used`, renumbered increasingly, with the same constraints and edge variables. -/
noncomputable def compress : SelEdgeData where
  I := ⟨A.used.card, A.I.cons.attach.map fun c =>
    ⟨Finset.univ.filter fun i => (A.usedIso i).1 ∈ c.1.scope,
     fun b => c.1.f fun x => b ⟨A.usedIso.symm ⟨x.1, A.scope_sub_used c.2 x.2⟩, by simp⟩⟩⟩
  nV := A.nV
  E := A.E
  xe e := A.usedIso.symm ⟨A.xe e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩

/-- The graph `G'` of the proof: vertices `V ∪ E` (`v < nV` a vertex, `nV + e` the edge `e`), every
edge adjacent to its ends. -/
def subdivGraph : SimpleGraph (Fin (A.nV + A.E.length)) :=
  SimpleGraph.fromRel fun a b => ∃ e : Fin A.E.length, (b : ℕ) = A.nV + e ∧
    (((A.E.get e).1 : ℕ) = a ∨ ((A.E.get e).2 : ℕ) = a)

/-- **The component RCSP instance of the proof of `cor:components-csp`**: `𝓘` with a variable `x_v` for
every `v ∈ V` (indices `|X| + v`) and the constraint `1[x_v = 1]`, no clauses, and the graph `G'`
with vertex variables `x_v` (vertices) and `x_e` (edges). -/
noncomputable def subdivData : ComponentRCSPInstance 1 where
  I := ⟨A.I.nX + A.nV, A.I.cons.map (liftC A.nV) ++
    (List.finRange A.nV).map fun v => unaryC (Fin.natAdd A.I.nX v) 1 0⟩
  clauses := []
  nv _ := A.nV + A.E.length
  G _ := A.subdivGraph
  dec _ := Classical.decRel _
  var _ a := if h : (a : ℕ) < A.nV then Fin.natAdd A.I.nX ⟨a, h⟩
    else Fin.castAdd A.nV (A.xe ⟨a - A.nV, by have := a.isLt; omega⟩)

end SelEdgeData

/-- A polynomial in one variable from a polynomial in `y_1` (`t = 1`). -/
noncomputable def toPoly1 : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval fun _ => Polynomial.X

/-- **cor:components-csp**, removal of unused variables. Tier **R**. Does not depend on
`TandonHyp`.

Paper's proof: "A variable that lies in no scope and is `x_e` for no edge `e` multiplies the
polynomial by `2`; assume that there are none, so that `𝓘` has at most `L + |E|` variables."

Formal: the polynomial is `2^{|X| - |used|}` times that of `compress`, which satisfies `Used`, keeps
`L`, the arity bound, `V` and `E`, and has `|X| ≤ L + |E|` variables.

Deviations: none. -/
def CorComponentsCspCompressR : Prop :=
  ∀ (B : ℕ) (A : SelEdgeData), A.Arity B →
    A.poly = Polynomial.C ((2 : ℚ) ^ (A.I.nX - A.used.card)) * A.compress.poly ∧
    A.compress.Used ∧ A.compress.Arity B ∧ A.compress.I.totalWidth = A.I.totalWidth ∧
    A.compress.nV = A.nV ∧ A.compress.E = A.E ∧
    A.compress.I.nX ≤ A.I.totalWidth + A.E.length

/-- **cor:components-csp**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: with every variable used, the polynomial of the statement is the component
polynomial of the new instance (`x_v` with `1[x_v = 1]` for `v ∈ V`) and `G'` (the subdivision);
the new instance has at most `S` variables and total width `L + |V|`, `G'` has `|V| + |E|` vertices
and at most `2|E|` edges, `𝒞_∨ = ∅`; apply the second bound of thm:components.

Formal: for fixed `B ≥ 1` and `c` there is `c'` such that for every `A` with arity `≤ B`, `Used`
and `encLen ≤ S^c`: the polynomial is `P` of `subdivData` (read in `ℚ[y]`); `subdivData` has arity
`≤ B`, no clauses, `S' ≤ 3S` (for its `S'` of def:component-data), `m' ≤ 2|E|`, and, if `S ≥ 1`,
encoding length `≤ S'^{c'}`.

Deviations. (a) The bound `S' ≤ 3S` (the paper: at most `S` variables, total width `L + |V|`,
`|V| + |E|` vertices, which give the same). -/
def CorComponentsCspR : Prop :=
  ∀ B c : ℕ, 1 ≤ B → ∃ c' : ℕ, ∀ A : SelEdgeData, A.Arity B → A.Used → A.encLen ≤ A.S ^ c →
    toPoly1 A.subdivData.P = A.poly ∧ A.subdivData.Arity B ∧ A.subdivData.clauses = [] ∧
    A.subdivData.S ≤ 3 * A.S ∧ A.subdivData.m ≤ 2 * A.E.length ∧
    (1 ≤ A.S → ComponentRCSPInstance.encLen A.subdivData ≤ A.subdivData.S ^ c')

/-- The problem of `cor:components-csp`. -/
noncomputable def selEdgeProblem : Problem where
  Inp := SelEdgeData
  Out := List ℚ
  spec A := PolyValues.coeffList A.poly
  size A := A.encLen

/-- **cor:components-csp** (selected edges). Tier **T** (stated, not to be proved in this model).
**Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `B ≥ 1` be fixed. Let `𝓘` be an instance of Ring CSP over `ℚ` with a set `X` of Boolean
variables, total width `L` and constraints on at most `B` variables each, let `V` be a finite set of
vertices and `E` a finite list of edges with ends in `V`, and let `x_e` be a variable of `𝓘` for every
`e ∈ E`. … If `𝓘` has a binary encoding of length `S^{O(1)}` for `S = L+|V|+|E|`, then the polynomial
`Σ_φ y^{k(φ)} Π_c f_c(φ|_{S_c}) ∈ ℚ[y]` can be computed in polynomial space and time `2^{O(τ(S))}`."

Formal: `TandonHyp M →` for fixed `B ≥ 1` and `c`, the bound `2^{O(τ(S))}` for `selEdgeProblem`
on the data with arity `≤ B` and `encLen ≤ S^c`.

Deviations. (a) Space out of scope. (b) Encoding `SelEdgeData.encLen`. -/
def CorComponentsCsp (M : TimeModel) : Prop :=
  TandonHyp M → ∀ B c : ℕ, 1 ≤ B →
    M.WithinExp selEdgeProblem {A | A.Arity B ∧ A.encLen ≤ A.S ^ c} (fun A => tau A.S)

/-! ## cor:tutte -/

/-- **The instance of the proof of `cor:tutte`**: a variable `x_e` and the constraint with value
`ω_e` at `x_e = 1` and `1` at `x_e = 0` for every edge `e`; `V = Fin n`, the edges of `G`. -/
def weightData {n : ℕ} (G : Multigraph n) (ω : Fin G.m → ℚ) : SelEdgeData where
  I := ⟨G.m, (List.finRange G.m).map fun e => unaryC e (ω e) 1⟩
  nV := n
  E := G.edges
  xe e := e

/-- The number of sets `A ⊆ E(G)` with `k(A) = i` and `|A| = h`. -/
noncomputable def tutteCount {n : ℕ} (G : Multigraph n) (i h : ℕ) : ℕ :=
  (Finset.univ.filter fun A : Finset (Fin G.m) => G.k A = i ∧ A.card = h).card

/-- **cor:tutte**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: the instance `weightData` has total width `m`, and the polynomial of
cor:components-csp for it is `Z_G(y, ω)`. For the Tutte polynomial, compute `Z_G(q, ω)` with all
weights equal to `j` for each `j ∈ [m+1]` and interpolate in `j`: this gives the numbers of sets
`A` with `k(A) = i` and `|A| = h`, which are the coefficients of `T(G;x,y)` in powers of `x - 1` and
`y - 1`; binomial expansion gives those in powers of `x` and `y`.

Formal: (a) `Z_G(y, ω) ∈ ℚ[y]` is the polynomial of `weightData`, which satisfies `Used`, has
constraints on one variable and `S = n + 2m`; (b) `#{A : k(A) = i, |A| = h} =
Σ_{j ∈ [m+1]} ν_{h,j} [y^i] Z_G(y, (j)_e)` with `ν` of lem:size-cost (`Batch1.nu`, inverse of
`(j^s)`); (c) `T(G;x,y) = Σ_{i ≤ n, h ≤ m} #{…} (x-1)^{i-k(E)} (y-1)^{h+i-n}`.

Deviations: none (the remark on parallel edges after the proof is not part of the statement). -/
def CorTutteR : Prop :=
  ∀ (n : ℕ) (G : Multigraph n) (ω : Fin G.m → ℚ),
    (multiTutte G Polynomial.X (fun e => Polynomial.C (ω e)) = (weightData G ω).poly ∧
      (weightData G ω).Used ∧ (weightData G ω).Arity 1 ∧ (weightData G ω).S = n + 2 * G.m) ∧
    (∀ i h : ℕ, (tutteCount G i h : ℚ) =
      ∑ j ∈ Finset.Icc 1 (G.m + 1),
        nu G.m h j * (multiTutte G Polynomial.X (fun _ => Polynomial.C (j : ℚ))).coeff i) ∧
    tutte G = ∑ i ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (G.m + 1),
      (tutteCount G i h : MvPolynomial (Fin 2) ℤ) *
        (MvPolynomial.X 0 - 1) ^ (i - G.k Finset.univ) * (MvPolynomial.X 1 - 1) ^ (h + i - n)

/-- A binary encoding length of a multigraph with rational edge weights. -/
def weightedLen {n : ℕ} (G : Multigraph n) (ω : Fin G.m → ℚ) : ℕ :=
  n + 1 + G.m * (2 * Nat.size n + 2) + ∑ e, ratBits (ω e)

/-- The problem "`Z_G(q, ω) ∈ ℚ[q]`" (coefficient list). -/
noncomputable def multiTutteProblem : Problem where
  Inp := Σ n : ℕ, Σ G : Multigraph n, (Fin G.m → ℚ)
  Out := List ℚ
  spec x := PolyValues.coeffList (multiTutte x.2.1 Polynomial.X (fun e => Polynomial.C (x.2.2 e)))
  size x := weightedLen x.2.1 x.2.2

/-- The problem "coefficients of `T(G;x,y)`" (degree `≤ n` in `x` and `≤ m` in `y`; mixed radix). -/
noncomputable def tutteProblem : Problem where
  Inp := Σ n : ℕ, Multigraph n
  Out := List ℤ
  spec x := mvCoeffList ![x.1 + 1, x.2.m + 1] (tutte x.2)
  size x := x.1 + 1 + x.2.m * (2 * Nat.size x.1 + 2)

/-- **cor:tutte** (multivariate Tutte polynomial). Tier **T** (stated, not to be proved in this
model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `G` be a graph with `n` vertices and `m` edges, possibly with loops and parallel edges,
and rational edge weights `ω` with a binary encoding of length `(n+m)^{O(1)}`. The polynomial
`Z_G(q,ω) ∈ ℚ[q]` and the coefficients of the Tutte polynomial `T(G;x,y)` can be computed in
polynomial space and time `2^{O(τ(n+m))}`."

Formal: `TandonHyp M →` for every `c`, the bound `2^{O(τ(n+m))}` for `Z_G(q, ω)` on the weighted
multigraphs with `weightedLen ≤ (n+m)^c`, and for the coefficients of `T(G;x,y)` on all multigraphs.

Deviations. (a) Space out of scope. (b) The coefficients of `T` are output for all exponents
`(a, b)` with `a ≤ n`, `b ≤ m` (both exponents of the definition are within these ranges). -/
def CorTutte (M : TimeModel) : Prop :=
  TandonHyp M →
    (∀ c : ℕ, M.WithinExp multiTutteProblem
      {x | weightedLen x.2.1 x.2.2 ≤ (x.1 + x.2.1.m) ^ c} (fun x => tau (x.1 + x.2.1.m))) ∧
    M.WithinExp tutteProblem Set.univ (fun x => tau (x.1 + x.2.m))

/-! ## thm:components-clauses -/

/-- A component RCSP instance with a further list `Ck` of constraints (the set `𝒞_k` of
thm:components-clauses), not counted in `L` (so `S` is that of the underlying data). -/
structure ComponentRCSPInstanceK (t : ℕ) where
  /-- The component RCSP instance without `𝒞_k`. -/
  D : ComponentRCSPInstance t
  /-- The constraints of `𝒞_k`. -/
  Ck : List (BoolConstraint D.I.nX ℚ)

namespace ComponentRCSPInstanceK

variable {t : ℕ} (Dk : ComponentRCSPInstanceK t)

/-- The constraints of `𝒞_k` take values in `{0,1}` and have at most `k` variables each. -/
def ZeroOne (k : ℕ) : Prop := ∀ c ∈ Dk.Ck, c.scope.card ≤ k ∧ ∀ b, c.f b = 0 ∨ c.f b = 1

/-- The weight of `φ`, constraints of `𝒞_k` included. -/
def weight (φ : Fin Dk.D.I.nX → Bool) : ℚ :=
  Dk.D.weight φ * (Dk.Ck.map fun c => c.f fun x => φ x).prod

/-- The component polynomial `P_𝓘` with the constraints of `𝒞_k`. -/
noncomputable def P : MvPolynomial (Fin t) ℚ :=
  ∑ φ : Fin Dk.D.I.nX → Bool,
    MvPolynomial.C (Dk.weight φ) * ∏ i, MvPolynomial.X i ^ Dk.D.kSel φ i

/-- A binary encoding length. -/
def encLen : ℕ := ComponentRCSPInstance.encLen Dk.D + (Dk.Ck.map boolConsLen).sum

/-- **The second route** (last paragraph of the proof): the constraints of `𝒞_k` among the further
constraints. -/
def fold : ComponentRCSPInstance t where
  I := ⟨Dk.D.I.nX, Dk.D.I.cons ++ Dk.Ck⟩
  clauses := Dk.D.clauses
  nv := Dk.D.nv
  G := Dk.D.G
  dec := Dk.D.dec
  var := Dk.D.var

end ComponentRCSPInstanceK

open Sparsification in
/-- The disjunction `δ_{c,b}` (text before thm:components-clauses): the literals `x` with
`b(x) = 0` and `¬x` with `b(x) = 1`, for `x ∈ S_c` (literal `(x, true)` is `x`). -/
def deltaCB {nX : ℕ} (c : BoolConstraint nX ℚ) (b : c.scope → Bool) : Finset (Lit nX) :=
  c.scope.attach.image fun x => (x.1, !b x)

open Sparsification in
/-- **The `k`-CNF `F`** of the proof: the disjunctions `δ_{c,b}` for `c ∈ 𝒞_k` and `f_c(b) = 0`. -/
def cnfOf {nX : ℕ} (Ck : List (BoolConstraint nX ℚ)) : CNF nX :=
  (Ck.map fun c => (Finset.univ.filter fun b => c.f b = 0).image (deltaCB c)).foldr (· ∪ ·) ∅

open Sparsification in
/-- A disjunction contains a literal and its negation. -/
def Tauto {nX : ℕ} (δ : Finset (Lit nX)) : Prop := ∃ x, (x, true) ∈ δ ∧ (x, false) ∈ δ

open Sparsification in
instance {nX : ℕ} (δ : Finset (Lit nX)) : Decidable (Tauto δ) := by
  unfold Tauto; infer_instance

open Sparsification in
/-- The constraint of a disjunction `δ`: scope = the variables that occur in `δ`, value `1` if `δ`
is true and `0` otherwise (for `δ = ∅`: empty scope, value `0`). -/
def disjCons {nX : ℕ} (δ : Finset (Lit nX)) : BoolConstraint nX ℚ :=
  ⟨δ.image Prod.fst, fun b =>
    if (δ.attach.filter fun l => b ⟨l.1.1, Finset.mem_image_of_mem _ l.2⟩ = l.1.2).Nonempty
    then 1 else 0⟩

open Sparsification in
/-- The clause of a disjunction of one or two literals (`none` otherwise). -/
noncomputable def toClause {nX : ℕ} (δ : Finset (Lit nX)) : Option (Clause nX) :=
  match δ.toList with
  | [l] => some ⟨l.1, l.2, l.1, l.2⟩
  | [l, l'] => some ⟨l.1, l.2, l'.1, l'.2⟩
  | _ => none

open Sparsification in
/-- **The leaf data `𝓘'_l`** of the proof of thm:components-clauses for a leaf `F_l`: `𝓘` with the
constraints of `𝒞_k` replaced by one constraint for every disjunction of `F_l` that does not contain
a literal and its negation (a clause, which joins `𝒞_∨`, if it has one or two literals; a
constraint `disjCons` otherwise, including the empty disjunction, of value `0`), and the clause
`x ∨ ¬x` for every `x ∈ X`. -/
noncomputable def leafData {t : ℕ} (Dk : ComponentRCSPInstanceK t) (G : CNF Dk.D.I.nX) : ComponentRCSPInstance t :=
  let ds := (G.filter fun δ => ¬ Tauto δ).toList
  { I := ⟨Dk.D.I.nX, Dk.D.I.cons ++ (ds.filter fun δ => δ.card = 0 ∨ 3 ≤ δ.card).map disjCons⟩
    clauses := Dk.D.clauses ++ ds.filterMap toClause ++
      (List.finRange Dk.D.I.nX).map fun x => ⟨x, true, x, false⟩
    nv := Dk.D.nv
    G := Dk.D.G
    dec := Dk.D.dec
    var := Dk.D.var }

/-- The parameter `s` of the proof of thm:components-clauses: the largest integer `s ≤ ℓ(S)` with
`s^{2k} λ(S)^{2k-2} ≤ ℓ(S)` (`σ = 1/s`). -/
def sParam (k S : ℕ) : ℕ :=
  Nat.findGreatest (fun s => s ^ (2 * k) * lam S ^ (2 * k - 2) ≤ ell S) (ell S)

/-- **thm:components-clauses**, exponent arithmetic. Tier **M**. Does not depend on `TandonHyp`.

Paper's proof ("The parameter"): there is `S_0` (depending on `k`) such that for `S ≥ S_0`,
`λ^{2k+2} ≤ ℓ`; with `s` the largest integer with `s^{2k} λ^{2k-2} ≤ ℓ` and `σ = 1/s`: `s ≥ 1`,
`σN ≤ 2ψ_k(S)` for `N ≤ S`, `(s log(2s))^{k-1} ≤ (xλ)^{k-1} ≤ √ℓ` (eq:clauses-B up to `c_k`),
`B_σ S/√ℓ ≤ c_k ψ_k(S)`, `s ≤ ℓ`, and `τ̂(S) ≤ ψ_k(S)`.

Formal: for `k ≥ 3` there is `S_0` such that for all `S ≥ S_0`, with `s = sParam k S`:
`λ^{2k+2} ≤ ℓ`, `1 ≤ s ≤ ℓ`, `S ≤ 2 s ψ_k(S)`, `(s log₂(2s))^{k-1} ≤ √ℓ`,
`S (s log₂(2s))^{k-1} / √ℓ ≤ ψ_k(S)` and `τ̂(S) ≤ ψ_k(S)`.

Deviations. (a) The constants `c_k` of `B_σ` and the conditions `1 + c_k√ℓ ≤ S`,
`max{B,k} ≤ √S` on `S_0` are left to the T proof (they only enlarge `S_0`). -/
def ClausesParamM : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ S0 : ℕ, ∀ S : ℕ, S0 ≤ S →
    lam S ^ (2 * k + 2) ≤ ell S ∧ 1 ≤ sParam k S ∧ sParam k S ≤ ell S ∧
    (S : ℝ) ≤ 2 * sParam k S * psi k S ∧
    ((sParam k S : ℝ) * Real.logb 2 (2 * sParam k S)) ^ (k - 1) ≤ Real.sqrt (ell S) ∧
    (S : ℝ) * ((sParam k S : ℝ) * Real.logb 2 (2 * sParam k S)) ^ (k - 1) / Real.sqrt (ell S) ≤
      psi k S ∧
    tauHat S ≤ psi k S

open Sparsification in
/-- **thm:components-clauses**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: (a) the disjunctions `δ_{c,b}` (`c ∈ 𝒞_k`) form a `k`-CNF `F` with at most
`2^k |𝒞_k|` disjunctions and `Π_{c ∈ 𝒞_k} f_c = 1[φ satisfies F]`; (b) for leaves `F_1, …, F_r` of
lem:sparsification, `1[φ ⊨ F] = Σ_l 1[φ ⊨ F_l]`, so `P = Σ_l P_l` with `P_l` the component polynomial
of `𝓘'_l`; `𝓘'_l` has the variables `X` (all in clauses), the graphs of `𝓘`, constraints outside the
clauses on at most `max{B,k}` variables and total width `L_l ≤ L + B_σ N`; (c) with the constraints
of `𝒞_k` among the further constraints, `𝓘` satisfies the hypotheses of thm:components with
`max{B,k}` for `B` and `S` at most `k(S + |𝒞_k|)`.

Formal: for `k ≥ 3`, `B ≥ 1` and data with arity `≤ B` whose `𝒞_k` is `0/1`-valued of arity `≤ k`:
(a) `P` is the sum of `D.weight φ · 1[φ ⊨ cnfOf 𝒞_k] · y^{k(φ)}`, `cnfOf 𝒞_k` is a `k`-CNF with at
most `2^k |𝒞_k|` disjunctions; (b) for every list of `k`-CNFs (leaves) with property (i) of
lem:sparsification for `cnfOf 𝒞_k`, each with at most `Bo |X|` literal occurrences ((iii) with
`Bo = B_σ`): `P = Σ_l P(leafData F_l)`, and every
`leafData F_l` has arity `≤ max{B,k}`, every variable in a clause, the same `n` and `|X|`, and total
width `≤ L + Bo |X|`; (c) `fold` has the same polynomial, arity `≤ max{B,k}`, the same clauses and
graphs, and `S_fold ≤ S + k |𝒞_k|`.

Deviations. (a) The leaves are any lists of `k`-CNFs with property (i) and the literal-occurrence
bound of (iii) (the statement does not fix the sparsification algorithm, which batch 1 states with a
listing map, `LemSparsificationM`). (b) `L_l` is bounded by `L + Bo |X|` (the paper: `L + B_σ N`, the
same with `N = |X|`). (c) In (c) the bound is `S + k|𝒞_k|` (the paper: `k(S + |𝒞_k|)`, weaker).
(d) Changed 2026-12-29 (new reviews required): the hypothesis on the leaves was a per-variable
bound `occ G x ≤ Bo` (earlier lem:sparsification); it is now the total bound `litOcc G ≤ Bo |X|`
of the restated lem:sparsification. -/
def ThmComponentsClausesR : Prop :=
  ∀ k B : ℕ, 3 ≤ k → 1 ≤ B → ∀ (t : ℕ) (Dk : ComponentRCSPInstanceK t), Dk.D.Arity B → Dk.ZeroOne k →
    (Dk.P = ∑ φ : Fin Dk.D.I.nX → Bool,
        MvPolynomial.C (Dk.D.weight φ * if Sat (cnfOf Dk.Ck) φ then 1 else 0) *
          ∏ i, MvPolynomial.X i ^ Dk.D.kSel φ i) ∧
    IsKCNF k (cnfOf Dk.Ck) ∧ (cnfOf Dk.Ck).card ≤ 2 ^ k * Dk.Ck.length ∧
    (∀ (leaves : List (CNF Dk.D.I.nX)) (Bo : ℕ),
      (∀ φ, leaves.countP (fun G => decide (Sat G φ)) = if Sat (cnfOf Dk.Ck) φ then 1 else 0) →
      (∀ G ∈ leaves, IsKCNF k G ∧ litOcc G ≤ Bo * Dk.D.I.nX) →
      Dk.P = (leaves.map fun G => (leafData Dk G).P).sum ∧
      ∀ G ∈ leaves, (leafData Dk G).Arity (max B k) ∧
        (∀ x, ∃ cl ∈ (leafData Dk G).clauses, cl.x = x) ∧
        (leafData Dk G).n = Dk.D.n ∧ (leafData Dk G).I.nX = Dk.D.I.nX ∧
        (leafData Dk G).I.totalWidth ≤ Dk.D.I.totalWidth + Bo * Dk.D.I.nX) ∧
    (Dk.fold.P = Dk.P ∧ Dk.fold.Arity (max B k) ∧ Dk.fold.clauses.length = Dk.D.clauses.length ∧
      Dk.fold.m = Dk.D.m ∧ Dk.fold.S ≤ Dk.D.S + k * Dk.Ck.length)

/-- The problem of thm:components-clauses: output `P_𝓘` (with `𝒞_k`). -/
noncomputable def compKProblem : Problem where
  Inp := Σ t : ℕ, ComponentRCSPInstanceK t
  Out := List ℚ
  spec D := mvCoeffList (fun i => D.2.D.nv i + 1) D.2.P
  size D := D.2.encLen

/-- **thm:components-clauses** (bounded constraints with values `0` and `1`). Tier **T** (stated,
not to be proved in this model). **Depends on `TandonHyp` and on `thm:tandon-width`**
(`ThmTandonWidthT`, both taken as hypotheses): the first bound goes through cor:components-width.

Paper: "Let `k ≥ 3` and `B ≥ 1` be fixed and `t ≥ 1`. Let a component RCSP instance be given, except that `𝒞`
has a further set `𝒞_k`, disjoint from `𝒞_∨`, of constraints with values in `{0,1}` on at most `k`
variables each; the bound `B` and the total width `L` apply to the constraints of
`𝒞 ∖ (𝒞_∨ ∪ 𝒞_k)`, and `S = |X| + L + n` with this `L`. If the data have an encoding of length
`S^{O(1)}`, then `P_𝓘` can be computed in polynomial space, in time `2^{O(ψ_k(S)+tℓ(S))}` and in time
`2^{O(τ̂(S+|𝒞_k|)+tℓ(S))}`."

Formal: `TandonHyp M → ThmTandonWidthT M →` for fixed `k ≥ 3`, `B ≥ 1` and `c`, both bounds for
`compKProblem` on the data with `t ≥ 1`, arity `≤ B`, `𝒞_k` `0/1`-valued of arity `≤ k` and
`encLen ≤ S^c`.

Deviations. (a) Space out of scope. (b) `lem:sparsification` is not a hypothesis (it is a result of
batch 1). -/
def ThmComponentsClauses (M : TimeModel) : Prop :=
  TandonHyp M → ThmTandonWidthT M → ∀ k B c : ℕ, 3 ≤ k → 1 ≤ B →
    let F : Set compKProblem.Inp :=
      {D | 1 ≤ D.1 ∧ D.2.D.Arity B ∧ D.2.ZeroOne k ∧ D.2.encLen ≤ D.2.D.S ^ c}
    M.WithinExp compKProblem F (fun D => psi k D.2.D.S + D.1 * ell D.2.D.S) ∧
    M.WithinExp compKProblem F
      (fun D => tauHat (D.2.D.S + D.2.Ck.length) + D.1 * ell D.2.D.S)

/-! ## thm:order-csp -/

/-- The data of thm:order-csp: `n` variables, comparisons `H` (the set `ℋ`) and order-invariant
constraints `C` with values in `ℚ[z]` (`r` of them). -/
structure OrderCspData where
  /-- Number of variables. -/
  n : ℕ
  /-- The comparisons `ℋ`. -/
  H : List (Comparison n)
  /-- The constraints `𝒞`. -/
  C : List (OrderConstraint n (Polynomial ℚ))

namespace OrderCspData

variable (A : OrderCspData)

/-- **The instance `𝓘^{(i)}`** of the proof: every variable with domain `{0, …, i-1}` (empty for
`i = 0`, written `lo = 1 > hi = 0`), the comparisons of `ℋ` and the constraints of `𝒞`. -/
def boxInst (i : ℕ) : OrderInst (Polynomial ℚ) :=
  ⟨A.n, fun _ => if i = 0 then 1 else 0, fun _ => i - 1, A.H, A.C⟩

/-- The sum of thm:order-csp: over the surjections `a : V → {0, …, j-1}` that satisfy the
comparisons of `ℋ`, of `Π_{c ∈ 𝒞} f_c(a|_{S_c})`. -/
noncomputable def surjSum (j : ℕ) : Polynomial ℚ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin A.n → Fin j =>
      Function.Surjective a ∧ ∀ h ∈ A.H, h.holds (fun x => ((a x : ℕ) : ℤ))),
    (A.C.map fun c => c.f fun x => ((a x : ℕ) : ℤ)).prod

/-- The encoding: that of `𝓘^{(n)}` in the format of lem:polynomial-values (domains, comparisons,
tables of the constraints on `{0, …, n-1}^{S_c}` with coefficient lists). -/
def encLen : ℕ := OrderInst.encLenBy polyBits (A.boxInst A.n)

end OrderCspData

/-- **thm:order-csp**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: for `i ∈ [j]`, the instance with domains `{0, …, i-1} ⊆ {0, …, n^C}`, the
comparisons of `ℋ` and the constraints of `𝒞` satisfies the hypotheses of lem:polynomial-values
with `n0 = n` and `m0 = |ℋ|`; for `i = 0` the partition function is `0`; by lem:surjections the sum
is a combination of these `j + 1` partition functions with integer coefficients.

Formal: for fixed `B, C ≥ 1` and `c` there is `c'` such that for all data with scopes of size
`≤ B`, degree bound `n^C` on the box `{0, …, n-1}`, `encLen ≤ n^c`, and `j ∈ [n]`:
`surjSum j = Σ_{i=0}^j (-1)^{j-i} C(j,i) Z(𝓘^{(i)})`, `Z(𝓘^{(0)}) = 0`, and for `i ∈ [j]`,
`𝓘^{(i)}` is in the class of lem:polynomial-values (`InClass B C`, degree bound `n^C`, encoding
`≤ n^{c'}`) with `n0 = n`, `m0 = |ℋ|`, `r = |𝒞|`.

Deviations. (a) The degree bound is required on the box `{0, …, n-1}` only (the values that occur);
as in `LemPolynomialValuesR`. -/
def ThmOrderCspR : Prop :=
  ∀ B C c : ℕ, 1 ≤ B → 1 ≤ C → ∃ c' : ℕ, ∀ A : OrderCspData, (∀ g ∈ A.C, g.scope.card ≤ B) →
    OrderInst.DegBound (A.n ^ C) (A.boxInst A.n) → A.encLen ≤ A.n ^ c →
    ∀ j : ℕ, 1 ≤ j → j ≤ A.n →
      A.surjSum j = ∑ i ∈ Finset.range (j + 1),
        (-1 : Polynomial ℚ) ^ (j - i) * (j.choose i : Polynomial ℚ) * (A.boxInst i).Z ∧
      (A.boxInst 0).Z = 0 ∧
      ∀ i ∈ Finset.Icc 1 j, (A.boxInst i).InClass B C ∧
        OrderInst.DegBound (A.n ^ C) (A.boxInst i) ∧
        OrderInst.encLenBy polyBits (A.boxInst i) ≤ A.n ^ c' ∧
        (A.boxInst i).n0 = A.n ∧ (A.boxInst i).m0 = A.H.length ∧ (A.boxInst i).r = A.C.length

/-- The problem of thm:order-csp: given the data and `j` (in binary), output the sum. -/
noncomputable def orderCspProblem : Problem where
  Inp := OrderCspData × ℕ
  Out := List ℚ
  spec x := PolyValues.coeffList (x.1.surjSum x.2)
  size x := x.1.encLen + Nat.size x.2

/-- **thm:order-csp** (orders and ordered partitions). Tier **T** (stated, not to be proved in this
model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `B ≥ 1` and `C ≥ 1` be fixed. Let `V` be a set of `n` variables, let `ℋ` be a set of
comparisons between variables of `V`, and let `𝒞` be a set of `r` order-invariant constraints, each
on at most `B` variables of `V`, whose constraint functions are defined on all assignments of
integers and take values in `ℚ[z]` of degree at most `n^C`. If `ℋ` and `𝒞` have a binary encoding of
length `n^{O(1)}`, then, for every `j ∈ [n]`, the sum over the surjections `a` from `V` to
`{0, …, j-1}` that satisfy the comparisons of `ℋ` of `Π_{c∈𝒞} f_c(a|_{S_c})` can be computed in
polynomial space, in time `2^{O(τ̂(n+r))}` and in time `2^{O(τ(n+|ℋ|+r))}`."

Formal: `TandonHyp M →` for fixed `B, C ≥ 1` and `c`, both bounds for `orderCspProblem` on the
inputs `(A, j)` with `j ∈ [n]`, scopes `≤ B`, degree bound `n^C` on the box, `encLen ≤ n^c`.

Deviations. (a) Space out of scope. (b) Degree bound on the box `{0, …, n-1}` only; the encoding
writes the constraints as tables on this box. -/
def ThmOrderCsp (M : TimeModel) : Prop :=
  TandonHyp M → ∀ B C c : ℕ, 1 ≤ B → 1 ≤ C →
    let F : Set orderCspProblem.Inp :=
      {x | 1 ≤ x.2 ∧ x.2 ≤ x.1.n ∧ (∀ g ∈ x.1.C, g.scope.card ≤ B) ∧
        OrderInst.DegBound (x.1.n ^ C) (x.1.boxInst x.1.n) ∧ x.1.encLen ≤ x.1.n ^ c}
    M.WithinExp orderCspProblem F (fun x => tauHat (x.1.n + x.1.C.length)) ∧
    M.WithinExp orderCspProblem F (fun x => tau (x.1.n + x.1.H.length + x.1.C.length))

/-! ## thm:directed -/

/-- The data of thm:directed: a component RCSP instance, a directed graph `H` on `Fin nH` (loops allowed, no
parallel arcs: a `Digraph`), a variable `x_v` for every vertex of `H`, a vertex `r` and sets
`W, T`. (`r : Fin nH` forces `nH ≥ 1`, as in the theorem.) -/
structure DirData (t : ℕ) where
  /-- The component RCSP instance. -/
  D : ComponentRCSPInstance t
  /-- Number of vertices of `H`. -/
  nH : ℕ
  /-- The directed graph. -/
  H : Digraph (Fin nH)
  /-- Decidable adjacency (`H` is given as input). -/
  decH : DecidableRel H.Adj
  /-- The variable of each vertex of `H`. -/
  xv : Fin nH → Fin D.I.nX
  /-- The root of (iv). -/
  r : Fin nH
  /-- The set `W` of (v). -/
  W : Finset (Fin nH)
  /-- The set `T` of (v). -/
  T : Finset (Fin nH)

/-- The five properties (i)–(v) of thm:directed. -/
inductive DirProp
  | acyclic
  | cyclic
  | strong
  | rooted
  | separated
  deriving DecidableEq

namespace DirData

variable {t : ℕ} (Dd : DirData t)

/-- `S = |X| + L + n + n_H`. -/
def S : ℕ := Dd.D.S + Dd.nH

/-- `m_H`, the number of arcs (loops included). -/
def mH : ℕ := haveI := Dd.decH; (arcList Dd.H).length

/-- The vertex set `U_φ` of `D_φ`. -/
def sel (φ : Fin Dd.D.I.nX → Bool) : Set (Fin Dd.nH) := {v | φ (Dd.xv v) = true}

/-- `D_φ = H[U]` has the property `Π` (via `Defs.lean` §F). -/
def holds : DirProp → Set (Fin Dd.nH) → Prop
  | .acyclic, U => AcyclicOn Dd.H U
  | .cyclic, U => CyclicOn Dd.H U
  | .strong, U => StrongOn Dd.H U
  | .rooted, U => RootedOn Dd.H U Dd.r
  | .separated, U => SeparatedOn Dd.H U Dd.W Dd.T

open Classical in
/-- `P_Π = Σ_φ 1[D_φ has Π] y^{k(φ)} Π_c f_c(φ|_{S_c})`. -/
noncomputable def PPi (pr : DirProp) : MvPolynomial (Fin t) ℚ :=
  ∑ φ : Fin Dd.D.I.nX → Bool,
    MvPolynomial.C (if Dd.holds pr (Dd.sel φ) then Dd.D.weight φ else 0) *
      ∏ i, MvPolynomial.X i ^ Dd.D.kSel φ i

/-- A binary encoding length: the component RCSP instance, `H` (adjacency matrix), the vertex variables,
`r`, `W`, `T`. -/
def encLen : ℕ :=
  ComponentRCSPInstance.encLen Dd.D + Dd.nH + Dd.nH ^ 2 + Dd.nH * (Nat.size Dd.D.I.nX + 1) +
    Nat.size Dd.nH + 2 * Dd.nH

end DirData

namespace Dir

variable {t : ℕ} (Dd : DirData t)

/-- `n0` of the instances of thm:directed: the variables of `𝓘_q` (without padding), `⊤_H`,
`α_v, β_v, γ^-_v, γ^+_v` (`4 n_H`), two further variables `e₁, e₂`, and `S` padding variables. -/
def n0 : ℕ := Comp.base Dd.D + (4 * Dd.nH + 3) + Dd.S

section idx

variable {N : ℕ} (h : Comp.base Dd.D + (4 * Dd.nH + 3) ≤ N)

lemma base_le (h : Comp.base Dd.D + (4 * Dd.nH + 3) ≤ N) : Comp.base Dd.D ≤ N :=
  le_trans (Nat.le_add_right _ _) h

/-- `⊤_H`. -/
def ixTopH : Fin N := ⟨Comp.base Dd.D, by omega⟩
/-- `α_v`. -/
def ixA (v : Fin Dd.nH) : Fin N := ⟨Comp.base Dd.D + 1 + v, by have := v.isLt; omega⟩
/-- `β_v`. -/
def ixB (v : Fin Dd.nH) : Fin N := ⟨Comp.base Dd.D + 1 + Dd.nH + v, by have := v.isLt; omega⟩
/-- `γ^-_v` (used in (ii), (iii)). -/
def ixGm (v : Fin Dd.nH) : Fin N := ⟨Comp.base Dd.D + 1 + 2 * Dd.nH + v, by have := v.isLt; omega⟩
/-- `γ^+_v` (used in (ii), (iii)). -/
def ixGp (v : Fin Dd.nH) : Fin N := ⟨Comp.base Dd.D + 1 + 3 * Dd.nH + v, by have := v.isLt; omega⟩
/-- `e₁`: `⊤_p` in (ii), (iii); `⊤_r` in (iv); `⊤_W` in (v); unused (domain `{0}`) in (i). -/
def ixE1 : Fin N := ⟨Comp.base Dd.D + 1 + 4 * Dd.nH, by omega⟩
/-- `e₂`: `ι` in (v); unused (domain `{0}`) otherwise. -/
def ixE2 : Fin N := ⟨Comp.base Dd.D + 2 + 4 * Dd.nH, by omega⟩

/-- The constraint of vertex `v` of `H` for the property `Π` (proof of thm:directed), on `x_v`, `⊥`,
`⊤_H`, `α_v`, `β_v` and, depending on `Π`, `γ^±_v`, `e₁`, `e₂`. With `sel = 1[x_v ≠ ⊥]` and
`unsel = 1[x_v = ⊥, α_v = ⊤_H, β_v = ⊥]`:
(i) `-1` if `sel` and `α_v = β_v`, `1` if `unsel`, else `0`;
(ii), (iii) `1` if `sel`, `α_v = β_v`, `γ^-_v = γ^+_v`, or if `unsel`, `γ^-_v = ⊥`, `γ^+_v = ⊤_p`;
(iv) for `r`: `1` if `sel` and `α_r = β_r = ⊤_r`; for `v ≠ r`: `1` if `sel` and `α_v = β_v`, or `unsel`;
(v) for `v ∈ W` (resp. `v ∈ T ∖ W`): `1` if `sel` and `α_v = β_v = ⊤_W` (resp. `ι`), or `unsel`;
otherwise as for `v ≠ r` in (iv). Values not listed are `0`. -/
def vtxCons (pr : DirProp) (v : Fin Dd.nH) : OrderConstraint N ℚ :=
  let h' := base_le Dd h
  let x := Comp.ixX Dd.D h' (Dd.xv v)
  let b := Comp.ixBot Dd.D h'
  let tH := ixTopH Dd h
  let a := ixA Dd h v
  let be := ixB Dd h v
  let gm := ixGm Dd h v
  let gp := ixGp Dd h v
  let e1 := ixE1 Dd h
  let e2 := ixE2 Dd h
  let unsel : (Fin N → Fin N → Bool) → Bool := fun lt =>
    eqOn lt x b && eqOn lt a tH && eqOn lt be b
  let sel : (Fin N → Fin N → Bool) → Bool := fun lt => !eqOn lt x b
  let plain : OrderConstraint N ℚ :=
    ocOfLt {x, b, tH, a, be} fun lt => if (sel lt && eqOn lt a be) || unsel lt then 1 else 0
  match pr with
  | .acyclic => ocOfLt {x, b, tH, a, be} fun lt =>
      if sel lt && eqOn lt a be then -1 else if unsel lt then 1 else 0
  | .cyclic | .strong => ocOfLt {x, b, tH, a, be, gm, gp, e1} fun lt =>
      if (sel lt && eqOn lt a be && eqOn lt gm gp) || (unsel lt && eqOn lt gm b && eqOn lt gp e1)
      then 1 else 0
  | .rooted =>
      if v = Dd.r then
        ocOfLt {x, b, tH, a, be, e1} fun lt =>
          if sel lt && eqOn lt a e1 && eqOn lt be e1 then 1 else 0
      else plain
  | .separated =>
      if v ∈ Dd.W ∨ v ∈ Dd.T then
        let π := if v ∈ Dd.W then e1 else e2
        ocOfLt {x, b, tH, a, be, e1, e2} fun lt =>
          if (sel lt && eqOn lt a π && eqOn lt be π) || unsel lt then 1 else 0
      else plain

/-- The comparisons of the arcs: `β_u < α_v` in (i), `β_u ≤ α_v` otherwise, for every arc `(u, v)`
(loops included); in (ii), (iii) also `γ^-_u ≤ γ^+_v` and `γ^-_v ≤ γ^+_u`. -/
def arcCmps (pr : DirProp) : List (Comparison N) :=
  haveI := Dd.decH
  (arcList Dd.H).flatMap fun e =>
    ⟨ixB Dd h e.1, ixA Dd h e.2, decide (pr = .acyclic)⟩ ::
      (if pr = .cyclic ∨ pr = .strong then
        [⟨ixGm Dd h e.1, ixGp Dd h e.2, false⟩, ⟨ixGm Dd h e.2, ixGp Dd h e.1, false⟩]
      else [])

/-- In (v), the comparisons of the clauses `¬x_v ∨ ¬x_v` for `v ∈ W ∩ T`. -/
def sepCmps (pr : DirProp) : List (Comparison N) :=
  if pr = .separated then
    ((List.finRange Dd.nH).filter fun v => v ∈ Dd.W ∧ v ∈ Dd.T).map fun v =>
      Comp.clauseCmp Dd.D (base_le Dd h) ⟨Dd.xv v, false, Dd.xv v, false⟩
  else []

end idx

/-- Lower ends of the domains of the variables after those of `𝓘_q` (offset `o` from
`Comp.base`): `⊤_H ∈ {q+1}`, `α_v ∈ {1, …, q+1}`, `β_v ∈ {0, …, q}`, `γ^-_v ∈ {0, …, p}` and
`γ^+_v ∈ {1, …, p+1}` in (ii), (iii) (else `{0}`), `e₁ ∈ {p+1}` in (ii), (iii), `{q}` in (iv), (v),
`{0}` in (i), `e₂ ∈ {1}` in (v) (else `{0}`), padding `{0}`. -/
def extLo (pr : DirProp) (p qq o : ℕ) : ℕ :=
  if o = 0 then qq + 1
  else if o ≤ Dd.nH then 1
  else if o ≤ 3 * Dd.nH then 0
  else if o ≤ 4 * Dd.nH then (if pr = .cyclic ∨ pr = .strong then 1 else 0)
  else if o = 4 * Dd.nH + 1 then
    (match pr with
      | .cyclic | .strong => p + 1
      | .rooted | .separated => qq
      | .acyclic => 0)
  else if o = 4 * Dd.nH + 2 then (if pr = .separated then 1 else 0)
  else 0

/-- Upper ends of these domains (see `extLo`). -/
def extHi (pr : DirProp) (p qq o : ℕ) : ℕ :=
  if o = 0 then qq + 1
  else if o ≤ Dd.nH then qq + 1
  else if o ≤ 2 * Dd.nH then qq
  else if o ≤ 3 * Dd.nH then (if pr = .cyclic ∨ pr = .strong then p else 0)
  else if o ≤ 4 * Dd.nH then (if pr = .cyclic ∨ pr = .strong then p + 1 else 0)
  else if o = 4 * Dd.nH + 1 then
    (match pr with
      | .cyclic | .strong => p + 1
      | .rooted | .separated => qq
      | .acyclic => 0)
  else if o = 4 * Dd.nH + 2 then (if pr = .separated then 1 else 0)
  else 0

/-- **The instance of the proof of thm:directed** for the property `Π`, the grid point `q` of
`𝓘_q` and the integers `p` (used in (ii), (iii)) and `qq` (the `q` of the proof): `𝓘_q` (its
variables, comparisons and further constraints, with the padding moved to the end), the variables
`⊤_H`, `α_v`, `β_v`, `γ^±_v`, `e₁`, `e₂` with the domains of `extLo`/`extHi`, the comparisons of the
arcs (`arcCmps`) and, in (v), of the clauses `¬x_v ∨ ¬x_v` for `v ∈ W ∩ T` (`sepCmps`), and one
constraint per vertex of `H` (`vtxCons`). -/
def inst (pr : DirProp) (q : Fin t → ℕ) (p qq : ℕ) : OrderInst ℚ where
  n0 := n0 Dd
  lo k := if k < Comp.base Dd.D then Comp.baseLo Dd.D q k
    else extLo Dd pr p qq (k - Comp.base Dd.D)
  hi k := if k < Comp.base Dd.D then Comp.baseHi Dd.D q k
    else extHi Dd pr p qq (k - Comp.base Dd.D)
  cmp := Comp.baseCmps Dd.D (base_le Dd (Nat.le_add_right _ _)) ++
    arcCmps Dd (Nat.le_add_right _ _) pr ++ sepCmps Dd (Nat.le_add_right _ _) pr
  further := Comp.baseFurther Dd.D (base_le Dd (Nat.le_add_right _ _)) ++
    (List.finRange Dd.nH).map (vtxCons Dd (Nat.le_add_right _ _) pr)

/-- **The post-processing** of the proof of thm:directed, from the values `Z q p qq` of the
instances: interpolation in `y` (`mvInterp`, nodes `q_i ∈ [n_i + 1]`) of
(i) `F(q, -1)` from `qq ∈ {0, …, n_H}`;
(ii) `Φ(q, -1, -1)` from `p, qq ∈ {0, …, n_H}`;
(iii) `-[p^1] Φ(q, p, -1)` from `p, qq ∈ {0, …, n_H}`;
(iv) `Ξ(q, 0)` from `qq ∈ [n_H]`;
(v) `Υ(q, 1)` from `qq ∈ {2, …, n_H + 2}`;
each extrapolation in `p` or `qq` by Lagrange interpolation at the stated nodes. -/
noncomputable def post (pr : DirProp) (Z : (Fin t → ℕ) → ℕ → ℕ → ℚ) : MvPolynomial (Fin t) ℚ :=
  let s := Finset.range (Dd.nH + 1)
  match pr with
  | .acyclic => mvInterp Dd.D.nv fun q => ∑ qq ∈ s, lagAt s qq (-1) * Z q 0 qq
  | .cyclic => mvInterp Dd.D.nv fun q =>
      ∑ p ∈ s, ∑ qq ∈ s, lagAt s p (-1) * lagAt s qq (-1) * Z q p qq
  | .strong => mvInterp Dd.D.nv fun q =>
      -∑ p ∈ s, ∑ qq ∈ s, (lagBasis s p).coeff 1 * lagAt s qq (-1) * Z q p qq
  | .rooted => mvInterp Dd.D.nv fun q =>
      ∑ qq ∈ Finset.Icc 1 Dd.nH, lagAt (Finset.Icc 1 Dd.nH) qq 0 * Z q 0 qq
  | .separated => mvInterp Dd.D.nv fun q =>
      ∑ qq ∈ Finset.Icc 2 (Dd.nH + 2), lagAt (Finset.Icc 2 (Dd.nH + 2)) qq 1 * Z q 0 qq

end Dir

/-- **thm:directed**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: the instances extend `𝓘_q` of thm:components by `⊤_H`, `α_v`, `β_v`, comparisons of
the arcs, at most two further variables, `γ^±_v` in (ii), (iii), and one constraint per vertex of
`H` on at most eight variables; their partition functions are `F(q, qq)`, `Φ(q, p, qq)`,
`Ξ(q, qq)`, `Υ(q, qq)` on a grid with `n_i + 1` values of `y_i` and `n_H + 1` values of `p` and of
`qq` (`n_H` for `Ξ`), and `P_Π` is their value at `qq ∈ {-1, 0, 1}` (and `p = -1`, or the coefficient
of `p^1`). Each instance has between `S` and `9S + t + 3` variables, at most
`|𝒞_∨| + n_H + 2m + 3m_H` comparisons, at most `S` further constraints on at most `max{B+1, 8}`
variables, domains in `{0, …, max{n_1, …, n_t, n_H + 1} + 2}` and encoding length `S^{O(1)}`;
there are at most `(S+1)^{t+2}` grid points.

Formal: for fixed `B ≥ 1` and `c` there is `c'` such that for all `t` and data with arity `≤ B`
and `encLen ≤ S^c`, and every property `Π`: `P_Π = post Π (Z ∘ inst Π)`; for every grid point
(`q_i ∈ [n_i + 1]`, `p ≤ n_H`, `qq ≤ n_H + 2`) the instance is in the class of thm:tandon for
`B' = max{B+1, 8}`, `C = 1`, with `encLen ≤ n0^{c'}`, `n0 = base + 4n_H + 3 + S`,
`m0 ≤ |𝒞_∨| + n_H + 2m + 3m_H`, `r ≤ S + 1`; the number of grid points is at most `2^{(t+2)ℓ(S)}`.

Deviations. (a) As in `ThmComponentsR` (a)–(c): constraints with empty scope folded into one
constraint on `⊥`, graphs `G_i` without vertices kept, tautological clauses kept. (b) All five
instances have the same variables (`γ^±_v`, `e₁`, `e₂` get the domain `{0}` where the paper does not
use them; such variables multiply `Z` by `1`), so `n0` is `base + 4n_H + 3 + S` rather than the
paper's count. (c) In (v) the clauses `¬x_v ∨ ¬x_v` (`v ∈ W ∩ T`) are added as their comparisons and
`T ∖ W` is used for `T` inside `vtxCons`. -/
def ThmDirectedR : Prop :=
  ∀ B c : ℕ, 1 ≤ B → ∃ c' : ℕ, ∀ (t : ℕ) (Dd : DirData t), Dd.D.Arity B →
    Dd.encLen ≤ Dd.S ^ c → ∀ pr : DirProp,
    Dd.PPi pr = Dir.post Dd pr (fun q p qq => (Dir.inst Dd pr q p qq).Z) ∧
    (∀ (q : Fin t → ℕ) (p qq : ℕ), (∀ i, 1 ≤ q i ∧ q i ≤ Dd.D.nv i + 1) → p ≤ Dd.nH →
      qq ≤ Dd.nH + 2 →
      (Dir.inst Dd pr q p qq).InClass (max (B + 1) 8) 1 ∧
      (Dir.inst Dd pr q p qq).encLen ≤ (Dir.inst Dd pr q p qq).n0 ^ c' ∧
      (Dir.inst Dd pr q p qq).n0 = Comp.base Dd.D + (4 * Dd.nH + 3) + Dd.S ∧
      (Dir.inst Dd pr q p qq).m0 ≤ Dd.D.clauses.length + Dd.nH + 2 * Dd.D.m + 3 * Dd.mH ∧
      (Dir.inst Dd pr q p qq).r ≤ Dd.S + 1) ∧
    ((∏ i, (Dd.D.nv i + 1) : ℕ) * ((Dd.nH + 1) ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((t + 2) * ell Dd.S)

/-- The problem of thm:directed for the property `Π`: output `P_Π`. -/
noncomputable def dirProblem (pr : DirProp) : Problem where
  Inp := Σ t : ℕ, DirData t
  Out := List ℚ
  spec D := mvCoeffList (fun i => D.2.D.nv i + 1) (D.2.PPi pr)
  size D := D.2.encLen

/-- **thm:directed** (selected directed subgraphs). Tier **T** (stated, not to be proved in this
model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `B ≥ 1` be fixed and `t ≥ 0`, let a component RCSP instance be given … Let `H` be a directed graph
with `n_H ≥ 1` vertices and `m_H` arcs, possibly with loops but without parallel arcs, let `x_v` be
a variable of `𝓘` for every vertex `v` of `H`, let `r` be a vertex of `H`, and let `W, T ⊆ V(H)` …
If `𝓘` has a binary encoding of length `S^{O(1)}` for `S = |X| + L + n + n_H`, then, for each of the
following properties `Π` of a directed graph `D`, the polynomial `P_Π` can be computed in polynomial
space, in time `2^{O(τ̂(S)+tℓ(S))}` and in time `2^{O(τ(S+|𝒞_∨|+m+m_H)+tℓ(S))}`: (i) `D` has no
directed cycle; (ii) every arc of `D` lies on a directed cycle of `D`; (iii) `D` is strongly
connected and has a vertex; (iv) `r` is a vertex of `D`, and every vertex of `D` is reachable from
`r` in `D`; (v) no vertex of `T` is reachable from a vertex of `W` in `D`."

Formal: `TandonHyp M →` for every `Π`, fixed `B ≥ 1` and `c`, both bounds for `dirProblem Π` on
the data with arity `≤ B` and `encLen ≤ S^c`. "The encoding of `𝓘`" is read as the encoding of all
the data (`DirData.encLen`).

Deviations. (a) Space out of scope. (b) The paper's hypothesis names the encoding of `𝓘`; the
graphs and `H` are part of the input and have length polynomial in `S` anyway. -/
def ThmDirected (M : TimeModel) : Prop :=
  TandonHyp M → ∀ (pr : DirProp) (B c : ℕ), 1 ≤ B →
    let F : Set (dirProblem pr).Inp := {D | D.2.D.Arity B ∧ D.2.encLen ≤ D.2.S ^ c}
    M.WithinExp (dirProblem pr) F (fun D => tauHat D.2.S + D.1 * ell D.2.S) ∧
    M.WithinExp (dirProblem pr) F
      (fun D => tau (D.2.S + D.2.D.clauses.length + D.2.D.m + D.2.mH) + D.1 * ell D.2.S)

/-! ## cor:directed-clauses -/

/-- The data of cor:directed-clauses: data of thm:directed with a further list `Ck` (the set `𝒞_k`),
not counted in `L`. -/
structure DirDataK (t : ℕ) where
  /-- The data without `𝒞_k`. -/
  Dd : DirData t
  /-- The constraints of `𝒞_k`. -/
  Ck : List (BoolConstraint Dd.D.I.nX ℚ)

namespace DirDataK

variable {t : ℕ} (A : DirDataK t)

/-- The component RCSP instance with `𝒞_k`. -/
def toK : ComponentRCSPInstanceK t := ⟨A.Dd.D, A.Ck⟩

open Classical in
/-- `P_Π` with the constraints of `𝒞_k`. -/
noncomputable def PPi (pr : DirProp) : MvPolynomial (Fin t) ℚ :=
  ∑ φ : Fin A.Dd.D.I.nX → Bool,
    MvPolynomial.C (if A.Dd.holds pr (A.Dd.sel φ) then A.toK.weight φ else 0) *
      ∏ i, MvPolynomial.X i ^ A.Dd.D.kSel φ i

/-- A binary encoding length. -/
def encLen : ℕ := A.Dd.encLen + (A.Ck.map boolConsLen).sum

/-- The data of thm:directed with the component RCSP instance replaced by `D'` (same variables). -/
def withD (D' : ComponentRCSPInstance t) (h : D'.I.nX = A.Dd.D.I.nX) : DirData t :=
  ⟨D', A.Dd.nH, A.Dd.H, A.Dd.decH, fun v => Fin.cast h.symm (A.Dd.xv v), A.Dd.r, A.Dd.W, A.Dd.T⟩

/-- **The leaf data** (proof of cor:directed-clauses): `H`, `x_v`, `r`, `W`, `T` with the leaf data
`leafData` of thm:components-clauses. -/
noncomputable def leaf (G : Sparsification.CNF A.Dd.D.I.nX) : DirData t :=
  A.withD (leafData A.toK G) rfl

/-- **The second route**: the constraints of `𝒞_k` among the further constraints. -/
def fold : DirData t := A.withD A.toK.fold rfl

end DirDataK

open Sparsification in
/-- **cor:directed-clauses**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: follow the proof of thm:components-clauses with `P_Π` for `P_𝓘`: the weight gets the
factor `1[D_φ has Π]`, which depends only on `φ`, so `P_Π = Σ_l P_l` over the leaves, with `P_l` the
polynomial `P_Π` of the leaf instance with the same graphs and variables; with the constraints of
`𝒞_k` among the further constraints, `𝓘` satisfies the hypotheses of thm:directed with `max{B,k}` for
`B` and `L + k|𝒞_k|` for `L`.

Formal: as `ThmComponentsClausesR` (b), (c) for `P_Π` and every property `Π`.

Deviations: as in `ThmComponentsClausesR`, including (d): the hypothesis on the leaves is the total
bound `litOcc G ≤ Bo |X|` (changed 2026-12-29 from `occ G x ≤ Bo`, new reviews required). -/
def CorDirectedClausesR : Prop :=
  ∀ k B : ℕ, 3 ≤ k → 1 ≤ B → ∀ (t : ℕ) (A : DirDataK t), A.Dd.D.Arity B → A.toK.ZeroOne k →
    ∀ pr : DirProp,
    (∀ (leaves : List (CNF A.Dd.D.I.nX)) (Bo : ℕ),
      (∀ φ, leaves.countP (fun G => decide (Sat G φ)) = if Sat (cnfOf A.Ck) φ then 1 else 0) →
      (∀ G ∈ leaves, IsKCNF k G ∧ litOcc G ≤ Bo * A.Dd.D.I.nX) →
      A.PPi pr = (leaves.map fun G => (A.leaf G).PPi pr).sum ∧
      ∀ G ∈ leaves, (A.leaf G).D.Arity (max B k) ∧
        (∀ x, ∃ cl ∈ (A.leaf G).D.clauses, cl.x = x) ∧
        (A.leaf G).S = A.Dd.S + ((A.leaf G).D.I.totalWidth - A.Dd.D.I.totalWidth) ∧
        (A.leaf G).D.I.totalWidth ≤ A.Dd.D.I.totalWidth + Bo * A.Dd.D.I.nX) ∧
    (A.fold.PPi pr = A.PPi pr ∧ A.fold.D.Arity (max B k) ∧
      A.fold.D.clauses.length = A.Dd.D.clauses.length ∧ A.fold.D.m = A.Dd.D.m ∧
      A.fold.mH = A.Dd.mH ∧ A.fold.S ≤ A.Dd.S + k * A.Ck.length)

/-- The problem of cor:directed-clauses for the property `Π`. -/
noncomputable def dirKProblem (pr : DirProp) : Problem where
  Inp := Σ t : ℕ, DirDataK t
  Out := List ℚ
  spec D := mvCoeffList (fun i => D.2.Dd.D.nv i + 1) (D.2.PPi pr)
  size D := D.2.encLen

/-- **cor:directed-clauses** (bounded constraints with values `0` and `1` for directed subgraphs).
Tier **T** (stated, not to be proved in this model). **Depends on `TandonHyp` and on
`thm:tandon-width`** (`ThmTandonWidthT`, both taken as hypotheses): the first bound goes through
cor:directed-width.

Paper: "Let `k ≥ 3` and `B ≥ 1` be fixed, and let `t ≥ 0`. Let `𝓘, X, 𝒞_∨, L`, the graphs `G_i` and
`H`, `P_Π` and `S = |X| + L + n_1 + ⋯ + n_t + n_H` be as in thm:directed, except that the
constraints of `𝓘` outside `𝒞_∨` are those of a set `𝒞_k` of any size, each with values in `{0,1}`
and on at most `k` variables, and further constraints with at most `B` variables each and total
width `L`. If `𝓘` has a binary encoding of length `S^{O(1)}`, then, for each property `Π` of
thm:directed (i) to (v), the polynomial `P_Π` can be computed in polynomial space, in time
`2^{O(ψ_k(S)+tℓ(S))}` and in time `2^{O(τ̂(S+|𝒞_k|)+tℓ(S))}`."

Formal: `TandonHyp M → ThmTandonWidthT M →` for every `Π`, fixed `k ≥ 3`, `B ≥ 1` and `c`, both
bounds for `dirKProblem Π` on the data with arity `≤ B`, `𝒞_k` `0/1`-valued of arity `≤ k` and
`encLen ≤ S^c`.

Deviations. (a) Space out of scope. (b) `lem:sparsification` is not a hypothesis. -/
def CorDirectedClauses (M : TimeModel) : Prop :=
  TandonHyp M → ThmTandonWidthT M → ∀ (pr : DirProp) (k B c : ℕ), 3 ≤ k → 1 ≤ B →
    let F : Set (dirKProblem pr).Inp :=
      {D | D.2.Dd.D.Arity B ∧ D.2.toK.ZeroOne k ∧ D.2.encLen ≤ D.2.Dd.S ^ c}
    M.WithinExp (dirKProblem pr) F (fun D => psi k D.2.Dd.S + D.1 * ell D.2.Dd.S) ∧
    M.WithinExp (dirKProblem pr) F
      (fun D => tauHat (D.2.Dd.S + D.2.Ck.length) + D.1 * ell D.2.Dd.S)

/-! ## prop:dense -/

namespace Dense

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Number of edges. -/
def m : ℕ := (edgeList G).length

/-- `∂(U)`: the number of edges with exactly one end in `U`. -/
def cut (U : Finset (Fin n)) : ℕ := (edgeList G).countP fun e => decide ((e.1 ∈ U) ≠ (e.2 ∈ U))

/-- The size of a maximum cut. -/
def maxCut : ℕ := Finset.univ.sup (cut G)

/-- The number of sets `U` with `∂(U)` maximum (twice the number of maximum cuts `{U, V ∖ U}` when
`n ≥ 1`). -/
def numMaxCutSets : ℕ := (Finset.univ.filter fun U => cut G U = maxCut G).card

/-- The polynomial `Σ_U z^{m - ∂(U)}` of the proof. -/
noncomputable def cutPoly : Polynomial ℚ :=
  ∑ U : Finset (Fin n), Polynomial.X ^ (m G - cut G U)

/-- `G_j`: every edge replaced by `j` parallel edges. -/
def rep (j : ℕ) : Multigraph n := ⟨(edgeList G).flatMap fun e => List.replicate j e⟩

end Dense

/-- **eq:potts** (Fortuin and Kasteleyn), used in the proof of prop:dense. Tier **M**. Does not
depend on `TandonHyp`.

Paper: for a graph `G`, an integer `q ≥ 1` and `b ∈ R`,
`Σ_{σ : V(G) → [q]} Π_{uv ∈ E(G)} (1 + b 1[σ_u = σ_v]) = Z_G(q, b)`.

Formal: for every multigraph on `Fin n` (loops and parallel edges allowed), commutative ring `R`,
`q ≥ 1` and `b ∈ R`.

Deviations: none (the identity holds also for `q = 0`; the statement keeps `q ≥ 1`). -/
def PropDensePottsM : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (G : Multigraph n) (q : ℕ) (b : R), 1 ≤ q →
    ∑ σ : Fin n → Fin q, (G.edges.map fun e => 1 + b * if σ e.1 = σ e.2 then 1 else 0).prod =
      multiTutte G (q : R) (fun _ => b)

/-- **The Tutte polynomial and `Z_G`** (Preliminaries, used in the proof of prop:dense). Tier
**M**. Does not depend on `TandonHyp`.

Paper: `(x-1)^{k(E(G))} (y-1)^n T(G;x,y) = Z_G((x-1)(y-1), ω)` when `ω_e = y - 1` for every edge.

Formal: for every multigraph on `Fin n` and all rationals `x, y`.

Deviations: none. -/
def PropDenseTutteM : Prop :=
  ∀ (n : ℕ) (G : Multigraph n) (x y : ℚ),
    (x - 1) ^ G.k Finset.univ * (y - 1) ^ n * MvPolynomial.aeval ![x, y] (tutte G) =
      multiTutte G ((x - 1) * (y - 1)) (fun _ => y - 1)

/-- **prop:dense**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: `Z_{G_j}(2, y-1) = Σ_U y^{j(m-∂(U))}` and `Z_{G_j}(2, y-1) = (x-1)^{k(E(G))}
(y-1)^n T(G_j;x,y)`; the values of `Σ_U z^{m-∂(U)}` at the `m+1` distinct points `z = y^j`,
`j ∈ [m+1]`, determine its coefficients, and twice the number of maximum cuts is its nonzero
coefficient of least degree; `G_j` has `n` vertices and at most `(m+1)m ≤ n^4` edges.

Formal: for a simple graph on `Fin n` and `(x, y)` with `(x-1)(y-1) = 2`, `y ∉ {-1, 0}`:
`Σ_U z^{m-∂(U)}` is the Lagrange interpolation at the nodes `y^j` (`j ∈ [m+1]`) of the values
`(x-1)^{k(E(G_j))} (y-1)^n T(G_j;x,y)`; `G_j` has at most `n^4` edges for `j ≤ m + 1`; the lowest
degree with a nonzero coefficient is `m - maxCut`, with coefficient the number of sets `U` with
`∂(U)` maximum.

Deviations. (a) The count of sets `U` (with `U` and `V ∖ U` both counted) is used for "twice the
number of maximum cuts" (equal for `n ≥ 1`). (b) `k(E(G_j))` is used for `k(E(G))` (equal for
`j ≥ 1`). -/
def PropDenseR : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : ℚ),
    (x - 1) * (y - 1) = 2 → y ≠ -1 → y ≠ 0 →
    Dense.cutPoly G = Lagrange.interpolate (Finset.Icc 1 (Dense.m G + 1)) (fun j : ℕ => y ^ j)
      (fun j => (x - 1) ^ (Dense.rep G j).k Finset.univ * (y - 1) ^ n *
        MvPolynomial.aeval ![x, y] (tutte (Dense.rep G j))) ∧
    (∀ j ∈ Finset.Icc 1 (Dense.m G + 1), (Dense.rep G j).m ≤ n ^ 4) ∧
    (Dense.cutPoly G).natTrailingDegree = Dense.m G - Dense.maxCut G ∧
    (Dense.cutPoly G).coeff (Dense.m G - Dense.maxCut G) = Dense.numMaxCutSets G

/-- The problem "`T(G;x,y)` at a fixed rational point" on multigraphs. -/
noncomputable def tuttePointProblem (x y : ℚ) : Problem where
  Inp := Σ n : ℕ, Multigraph n
  Out := ℚ
  spec G := MvPolynomial.aeval ![x, y] (tutte G.2)
  size G := G.1 + 1 + G.2.m * (2 * Nat.size G.1 + 2)

/-- The problem "number of maximum cuts" on simple graphs (output: the number of sets `U` with
`∂(U)` maximum). -/
def maxCutProblem : Problem where
  Inp := Σ n : ℕ, Σ G : SimpleGraph (Fin n), DecidableRel G.Adj
  Out := ℕ
  spec G := haveI := G.2.2; Dense.numMaxCutSets G.2.1
  size G := G.1 + G.1 ^ 2

/-- `g(n) = o(n)`: for every `ε > 0`, eventually `g(n) ≤ ε n`. -/
def LittleOId (g : ℕ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ n ≥ N0, g n ≤ ε * n

/-- **prop:dense** (dense graphs). Tier **T** (stated, not to be proved in this model). Does not
depend on `TandonHyp`; its hypothesis is the proposition's own (an algorithm for `T(G;x,y)`).

Paper: "Let `(x,y) ∈ ℚ²` with `(x-1)(y-1) = 2` and `y ∉ {-1, 0}`. Suppose that an algorithm computes
`T(G;x,y)` in time `2^{o(n)} m^{O(1)}` for every graph `G`, parallel edges allowed, with `n` vertices
and `m` edges. Then an algorithm computes the number of maximum cuts of every simple graph with
`n` vertices in time `2^{o(n)}`."

Formal: if one algorithm of `M` computes `T(G;x,y)` within `2^{g(n)} (m+1)^d` with `g(n) = o(n)`,
then one algorithm computes the number of maximum-cut sets within `2^{g'(n)}` with `g'(n) = o(n)`.

Deviations. (a) The `o(n)` functions are explicit (`LittleOId`), so each side is one algorithm with
one time bound (DESIGN.md §2.2 proposed the reading `∀ ε ∃ K`, which allows one algorithm per `ε`;
this form is closer to the paper). (b) `m^{O(1)}` is `(m+1)^d`. (c) The output counts the sets `U`
(twice the number of maximum cuts for `n ≥ 1`). -/
def PropDense (M : TimeModel) : Prop :=
  ∀ x y : ℚ, (x - 1) * (y - 1) = 2 → y ≠ -1 → y ≠ 0 →
    (∃ (g : ℕ → ℝ) (d : ℕ), LittleOId g ∧
      M.Within (tuttePointProblem x y) Set.univ
        (fun G => (2 : ℝ) ^ g G.1 * ((G.2.m : ℝ) + 1) ^ d)) →
    ∃ g : ℕ → ℝ, LittleOId g ∧ M.Within maxCutProblem Set.univ (fun G => (2 : ℝ) ^ g G.1)

/-! ## lem:vertex-encoding (i), (ii) -/

/-- The data of lem:vertex-encoding: a component RCSP instance with a list `𝒞_k` (empty in (i)), vertices
`Fin nV` with variables `x_v` (pairwise distinct: a hypothesis), `θ ∈ {0,1}`, a family `𝓕` of sets
of vertices and costs `κ_v`. -/
structure VEData (t : ℕ) where
  /-- The component RCSP instance and `𝒞_k`. -/
  Dk : ComponentRCSPInstanceK t
  /-- Number of vertices of `V`. -/
  nV : ℕ
  /-- The variables `x_v`. -/
  xV : Fin nV → Fin Dk.D.I.nX
  /-- The value `θ` (`true` for `1`). -/
  θ : Bool
  /-- The family `𝓕`. -/
  F : List (Finset (Fin nV))
  /-- The costs. -/
  κ : Fin nV → ℕ

namespace VEData

variable {t : ℕ} (A : VEData t)

/-- `S = |X| + L + n + |𝓕|`. -/
def S : ℕ := A.Dk.D.S + A.F.length

/-- `S' = S + |𝒞_∨| + Σ_{F ∈ 𝓕} |F| + m`. -/
noncomputable def S' : ℕ := A.S + A.Dk.D.clauses.length + (A.F.map Finset.card).sum + A.Dk.D.m

/-- `U_φ = {v : φ(x_v) = θ}`. -/
def U (φ : Fin A.Dk.D.I.nX → Bool) : Finset (Fin A.nV) := Finset.univ.filter fun v => φ (A.xV v) = A.θ

open Classical in
/-- `Φ_𝓘(s, h, a)`: the sum of the weights of the `φ` with `|U_φ| = s`, `κ(U_φ) = h`, `k_i(φ) = a_i`
and `U_φ ∩ F ≠ ∅` for `F ∈ 𝓕` (constraints of `𝒞_k` included in the weight). -/
noncomputable def Phi (s h : ℤ) (a : Fin t → ℤ) : ℚ :=
  ∑ φ ∈ Finset.univ.filter (fun φ : Fin A.Dk.D.I.nX → Bool =>
      ((A.U φ).card : ℤ) = s ∧ (costOf A.κ (A.U φ) : ℤ) = h ∧ (∀ i, (A.Dk.D.kSel φ i : ℤ) = a i) ∧
      ∀ F ∈ A.F, (A.U φ ∩ F).Nonempty),
    A.Dk.weight φ

/-- A binary encoding length. -/
def encLen : ℕ :=
  A.Dk.encLen + A.nV * (Nat.size A.Dk.D.I.nX + 1) + 1 +
    (A.F.map fun F => F.card * (Nat.size A.nV + 1) + 1).sum + ∑ v, Nat.size (A.κ v)

/-- **The instance `𝓘'`** of the proof, with the constraints of lem:size-cost for `j, j'`: variables
`X` and `x'_F` (indices `|X| + f` for the `f`-th set of `𝓕`), the constraints of `𝓘` (lifted), the
constraint on `x'_F` with value `-1` at `1` and `1` at `0`, the clauses of `𝓘` and, for `F ∈ 𝓕` and
`u ∈ F`, the clause `¬x'_F ∨ ¬x_u` (`θ = 1`) or `¬x'_F ∨ x_u` (`θ = 0`); the same graphs and vertex
variables; `𝒞_k` lifted; and (lem:size-cost, `W = {x_v}`, `θ_{x_v} = θ`) for every `v ∈ V` the
constraint on `x_v` with value `j j'^{κ_v}` at `θ` and `1` otherwise. -/
def scData (j j' : ℕ) : ComponentRCSPInstanceK t where
  D :=
    { I := ⟨A.Dk.D.I.nX + A.F.length,
        A.Dk.D.I.cons.map (liftC A.F.length) ++
          (List.finRange A.F.length).map (fun f => unaryC (Fin.natAdd A.Dk.D.I.nX f) (-1) 1) ++
          (List.finRange A.nV).map fun v =>
            ⟨{Fin.castAdd A.F.length (A.xV v)}, fun b =>
              if b ⟨_, Finset.mem_singleton_self _⟩ = A.θ then (j : ℚ) * (j' : ℚ) ^ A.κ v else 1⟩⟩
      clauses := A.Dk.D.clauses.map (liftCl A.F.length) ++
        (List.finRange A.F.length).flatMap fun f =>
          ((List.finRange A.nV).filter fun u => u ∈ A.F.get f).map fun u =>
            ⟨Fin.natAdd A.Dk.D.I.nX f, false, Fin.castAdd A.F.length (A.xV u), !A.θ⟩
      nv := A.Dk.D.nv
      G := A.Dk.D.G
      dec := A.Dk.D.dec
      var := fun i v => Fin.castAdd A.F.length (A.Dk.D.var i v) }
  Ck := A.Dk.Ck.map (liftC A.F.length)

/-- **The `k = 2` route** of (ii): the constraints of `𝒞_2` replaced by their clauses (and those with
empty scope among the further constraints), via `leafData` of thm:components-clauses applied to the
`2`-CNF `cnfOf 𝒞_2` (which also adds the clauses `x ∨ ¬x`, of value `1`). -/
noncomputable def k2 : VEData t :=
  ⟨⟨leafData A.Dk (cnfOf A.Dk.Ck), []⟩, A.nV, A.xV, A.θ, A.F, A.κ⟩

end VEData

/-- **lem:vertex-encoding** (i), (ii), reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: for `W = {x_v : v ∈ V}`, `θ_{x_v} = θ`, the costs `κ_v`, `N = S ≥ |V|`,
`R = ℚ[y_1, …, y_t]` and `μ(φ) = y^{k(φ)}`, the sum `Ψ_{s,h}` of lem:size-cost for `𝓘'` is
`Σ_a Φ_𝓘(s,h,a) y^a`; `𝓘'` has `|X| + |𝓕|` variables, at most `|𝒞_∨| + Σ_F |F|` clauses and further
constraints on at most `B` variables of total width `L + |𝓕|`, so its `S` is at most `2S`; by the
text after lem:size-cost (the instances `𝓘'[j,j']`, total width at most `N` larger) the bounds of
thm:components (thm:components-clauses for `k ≥ 3`) apply. For `k = 2`, the constraints of `𝒞_2`
are products of clauses, and replacing them changes neither `S` nor `Φ`.

Formal: for fixed `B, C ≥ 1`, data with arity `≤ B`, injective `x_v` and `κ_v ≤ S^C`, and all
integers `s, h`: `Σ_{a ≤ n} Φ(s,h,a) y^a = Σ_{j ∈ [S+1]} Σ_{j' ∈ [S^{C+1}+1]} γ^{s,h}_{j,j'}
P(scData j j')` (`γ` of lem:size-cost with `N = S`); every `scData j j'` has arity `≤ B`, `S ≤ 3S`,
`|𝒞_∨| + Σ_F |F|` clauses, the same `m` and `|𝒞_k|`, and keeps the property "`𝒞_k` is `0/1`-valued of
arity `≤ k`"; if `𝒞_k` has arity `≤ 2`, the `k = 2` route `k2` has no `𝒞_k`, the same `Φ` and `S`
and arity `≤ B`.

Deviations. (a) The intermediate `𝓘'` and the instances `𝓘'[j,j']` of lem:size-cost are one
construction (`scData`); its size bound `3S` includes the `N`-fold growth of the width. -/
def LemVertexEncodingR : Prop :=
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∀ (t : ℕ) (A : VEData t), A.Dk.D.Arity B → Function.Injective A.xV →
    (∀ v, A.κ v ≤ A.S ^ C) →
    (∀ s h : ℤ,
      ∑ a ∈ Fintype.piFinset (fun i => Finset.range (A.Dk.D.nv i + 1)),
          MvPolynomial.C (A.Phi s h (fun i => (a i : ℤ))) * ∏ i, MvPolynomial.X i ^ a i =
        ∑ j ∈ Finset.Icc 1 (A.S + 1), ∑ j' ∈ Finset.Icc 1 (A.S ^ (C + 1) + 1),
          MvPolynomial.C (gamma A.S C s h j j') * (A.scData j j').P) ∧
    (∀ j j' : ℕ, (A.scData j j').D.Arity B ∧ (A.scData j j').D.S ≤ 3 * A.S ∧
      (A.scData j j').D.clauses.length = A.Dk.D.clauses.length + (A.F.map Finset.card).sum ∧
      (A.scData j j').D.m = A.Dk.D.m ∧ (A.scData j j').Ck.length = A.Dk.Ck.length ∧
      ∀ k, A.Dk.ZeroOne k → (A.scData j j').ZeroOne k) ∧
    (A.Dk.ZeroOne 2 → A.k2.Dk.Ck = [] ∧ A.k2.S = A.S ∧ A.k2.Dk.D.Arity B ∧
      ∀ s h a, A.k2.Phi s h a = A.Phi s h a)

/-- The problem of lem:vertex-encoding: given the data and `(s, h, a)` (in binary), output
`Φ_𝓘(s, h, a)`. -/
noncomputable def veProblem : Problem where
  Inp := Σ t : ℕ, VEData t × ℤ × ℤ × (Fin t → ℤ)
  Out := ℚ
  spec x := x.2.1.Phi x.2.2.1 x.2.2.2.1 x.2.2.2.2
  size x := x.2.1.encLen + intBits x.2.2.1 + intBits x.2.2.2.1 + ∑ i, intBits (x.2.2.2.2 i)

/-- The inputs of lem:vertex-encoding for fixed `B, C, c`: `t ≥ 1`, arity `≤ B`, injective `x_v`,
costs `≤ S^C`, encoding `≤ S^c`, and the index `(s, h, a)` in the range where `Φ` can be nonzero
(`0 ≤ s ≤ |V|`, `0 ≤ h ≤ |V| S^C`, `0 ≤ a_i ≤ n_i`). -/
def veFamily (B C c : ℕ) : Set veProblem.Inp :=
  {x | 1 ≤ x.1 ∧ x.2.1.Dk.D.Arity B ∧ Function.Injective x.2.1.xV ∧
    (∀ v, x.2.1.κ v ≤ x.2.1.S ^ C) ∧ x.2.1.encLen ≤ x.2.1.S ^ c ∧
    0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.1.nV ∧ 0 ≤ x.2.2.2.1 ∧
    x.2.2.2.1 ≤ (x.2.1.nV : ℤ) * (x.2.1.S : ℤ) ^ C ∧
    ∀ i, 0 ≤ x.2.2.2.2 i ∧ x.2.2.2.2 i ≤ x.2.1.Dk.D.nv i}

/-- **lem:vertex-encoding (i)**. Tier **T** (stated, not to be proved in this model). **Depends on
`TandonHyp`** (taken as a hypothesis).

Paper: "Let `B, C ≥ 1` be fixed and `t ≥ 1`, and for the data above let `S = |X| + L + n + |𝓕|`.
For the `S` of each part, let `κ_v ∈ {0, …, S^C}` for every `v ∈ V` and
`S' = S + |𝒞_∨| + Σ_{F∈𝓕} |F| + m`. (i) If `𝓘` has a binary encoding of length `S^{O(1)}`, then every
`Φ_𝓘(s,h,a)` can be computed in polynomial space, in time `2^{O(τ̂(S)+tℓ(S))}` and in time
`2^{O(τ(S')+tℓ(S))}`."

Formal: `TandonHyp M →` for fixed `B, C ≥ 1` and `c`, both bounds for `veProblem` on `veFamily`
with `𝒞_k = ∅`.

Deviations. (a) Space out of scope. (b) The index `(s, h, a)` is restricted to the range where `Φ`
can be nonzero (outside it `Φ = 0`); otherwise reading a long index would exceed the bound. -/
def LemVertexEncodingI (M : TimeModel) : Prop :=
  TandonHyp M → ∀ B C c : ℕ, 1 ≤ B → 1 ≤ C →
    let F : Set veProblem.Inp := {x | x ∈ veFamily B C c ∧ x.2.1.Dk.Ck = []}
    M.WithinExp veProblem F (fun x => tauHat x.2.1.S + x.1 * ell x.2.1.S) ∧
    M.WithinExp veProblem F (fun x => tau x.2.1.S' + x.1 * ell x.2.1.S)

/-- **lem:vertex-encoding (ii)** for `k = 2`. Tier **T** (stated, not to be proved in this model).
**Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "(ii) If, for a fixed `k ≥ 2`, `𝓘` also has a set `𝒞_k` of constraints with values in `{0,1}`
on at most `k` variables each, in any number, not counted in `L`, then this can be done in
polynomial space and in time `2^{O(ψ_k(S)+tℓ(S))}` if `k ≥ 3` and `2^{O(τ̂(S)+tℓ(S))}` if `k = 2`."

Formal: `TandonHyp M →` for fixed `B, C ≥ 1` and `c`, the bound `2^{O(τ̂(S)+tℓ(S))}` on `veFamily`
with `𝒞_k` `0/1`-valued of arity `≤ 2`.

Deviations: as in `LemVertexEncodingI`. -/
def LemVertexEncodingII2 (M : TimeModel) : Prop :=
  TandonHyp M → ∀ B C c : ℕ, 1 ≤ B → 1 ≤ C →
    M.WithinExp veProblem {x | x ∈ veFamily B C c ∧ x.2.1.Dk.ZeroOne 2}
      (fun x => tauHat x.2.1.S + x.1 * ell x.2.1.S)

/-- **lem:vertex-encoding (ii)** for `k ≥ 3`. Tier **T** (stated, not to be proved in this model).
**Depends on `TandonHyp` and on `thm:tandon-width`** (`ThmTandonWidthT`, both taken as
hypotheses), through thm:components-clauses.

Paper: see `LemVertexEncodingII2`.

Formal: `TandonHyp M → ThmTandonWidthT M →` for fixed `k ≥ 3`, `B, C ≥ 1` and `c`, the bound
`2^{O(ψ_k(S)+tℓ(S))}` on `veFamily` with `𝒞_k` `0/1`-valued of arity `≤ k`.

Deviations: as in `LemVertexEncodingI`. -/
def LemVertexEncodingII3 (M : TimeModel) : Prop :=
  TandonHyp M → ThmTandonWidthT M → ∀ k B C c : ℕ, 3 ≤ k → 1 ≤ B → 1 ≤ C →
    M.WithinExp veProblem {x | x ∈ veFamily B C c ∧ x.2.1.Dk.ZeroOne k}
      (fun x => psi k x.2.1.S + x.1 * ell x.2.1.S)

end PaperII.Batch2
