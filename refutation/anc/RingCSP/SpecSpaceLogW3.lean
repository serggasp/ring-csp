/-
Ring CSP paper, Lean specification: phase 3 of the space bounds in `log W`, the rows (S) of
`tab:weighted` and the rows of `tab:further` that phases 1 and 2 leave open (statements only, no
proofs).

## What the paper says

* `prop:space`(`it:space-costs`): computing the coefficients one at a time, the algorithms of the
  rows (G), (K) and (S) of `tab:weighted` and of every row of `tab:further` but the last meet
  their time bounds in space polynomial in the input size and in `log W`.
  (`it:space-ring`: the same rows in space polynomial in the input size and in the bit length of
  an element of the ring.)
* Rows (S) of `tab:weighted`, time `O_δ(2^{δp})` times a polynomial in `W` and the size, by
  `cor:costs` (the width reduction of `cor:wide`, then the leaves counted by weight): Dominating
  Set, also independent and total, with vertex weights (`p` = vertices); Hitting Set with at most
  `An` sets of more than `k` elements, element weights (`p` = elements); Set Cover with set
  weights and at most `Am` elements (`p` = sets). Encodings: one Boolean variable per vertex,
  element or set; the closed (open) neighbourhoods, the sets, the sets containing an element as
  positive clauses; for the independent version also `¬x_u ∨ ¬x_v` on the edges; the weight
  constraint `t^{wt(v) x_v}`.
* `tab:further`, the rows other than the connected one (phase 1) and the last (excluded):
  - Vertex Cover with positive integer vertex weights, decision, parameter the weight `h` of the
    cover, time `2^{O(h log log h/√log h)}`: the half-integral optimum of the linear program
    leaves at most `2h` vertices ([Nemhauser and Trotter](https://doi.org/10.1007/BF01580444)),
    weights capped at `h + 1`, then the row (K).
  - Independent Set of size at least `h`, Dominating Set of size at most `h`, maximum degree `Δ`,
    time `2^{O(h/√log h)}` (constant after `Δ`): we may assume `n ≤ (Δ+1)h`; then the sparse
    bound.
  - CSPs with `n` Boolean variables, scopes of size at most `n^{9/10}`, total size `O(n)`,
    constraints given by circuits, counting, time `2^{O(n/√log n)}`: `cor:large-constraints`
    with `α = 1/10` over `ℤ/2^{n+1}`.
  - The number of list edge colourings, parameter `ℓ* = Σ_e |L_e|`, time
    `2^{O(ℓ*/√log ℓ*)}`: Boolean `x_{e,c}`, "exactly one" at every edge and "at most one" at
    every vertex and colour; `rem:bond-two` and `cor:small-width`(`it:sw-structured`).

## What is stated here

Two models, chosen per row by whether the instance carries data that can be queried.

**A. Register programs over `𝔾_{2,ν,β}` with the weights queried** (the model of
`RingCSPSpecSpaceLogW` and `RingCSPSpecSpaceLogW2`, their deviations 1–5: program text free and
non-uniform in the structure of the instance, the weights read only through the coefficient
queries `[w_i = e]` and the Teichmüller point queries, every admissible modulus `f`, the time the
SUM of the bit costs of the programs, the space the largest space of a program):
* `CorWideLinLogW` (the form of `cor:costs` that the rows (S) use): a CNF formula on `n`
  variables with at most `A n` clauses of more than `k` literals; the number of satisfying
  assignments of each weight `a ≤ n W`, one program per `a` over `𝔾_{2,n+1,β}`,
  `β = betaFor 1 (nW)`; total cost `sBound c δ n W = c 2^{δ n} (nW + 2)^c`, space
  `logSpace c n 1 W`, `c` after `k`, `A`, `δ`.
* `TabSDomLogW`, `TabSHittingLogW`, `TabSSetCoverLogW`: the three rows (S), counts by weight,
  same ring, bounds in the parameter of the row.
* `TabFVertexCoverLogW` (the Vertex Cover row of `tab:further`): runs labelled by the weights
  `a ≤ h` (`RingCSPSpecSpaceLogW2.QAlg`), over `𝔾_{2,ν,β}` with `ν = n'' + 1`, `n''` the number of
  vertices of value `≥ 1/2` in a half-integral optimum `x`; the program text depends on the graph,
  `h` and `x` (deviation 3); the capped weights `min(w, h+1)` are queried; some run ends nonzero
  iff a vertex cover of weight `≤ h` exists; total cost `linBound c h 1 h`, space
  `logSpace c h 1 h`.

**B. Register programs over every commutative ring with symbolic constraint values** (the model
of `RingCSPSpecSpace.RComputesWithin` and `RingCSPSpecSpace4`: the program queries the constraint values
or the matrix-product factors and must compute the partition function of a fixed shape for every
ring and all query answers; a ring element is one unit of space). For the unweighted rows the
instance has no data to query, and in model A a program could hard-wire the answer (deviation 1).
* `TabFIndSetDegLogW`, `TabFDomSetDegLogW`: maximum degree `Δ`; the kernel statement (if
  `n ≥ (Δ+1)h` an independent set of size `h` exists; if `n > (Δ+1)h` no dominating set of size
  `≤ h` exists), the program for the encoding shape when the kernel does not decide (time
  `2^{c h/√log₂(2+h)}`, `a (h+1)^e` registers, `c`, `a`, `e` after `Δ`), and the coefficients of
  the partition function at the values of the encoding over `ℤ[X]`: the numbers of independent
  (dominating) sets of each size.
* `TabFCircuitCspLogW`: `RingCSPSpecSpace4.CorLargeConstraintsSpace` at `c = 1/10` with `S.n = n`,
  and the count read off over `ℤ/2^{n+1}` (constraint values in `{0, 1}`; the circuits are the
  constraint oracle, as in the paper, which does not count their evaluation).
* `TabFListEdgeColLogW`: the matrix-product shape of the encoding (bond dimension `2`), the
  program of `cor:small-width`(`it:sw-structured`) for it (time `2^{c ℓ*/√log₂(2+ℓ*)}`,
  `a (ℓ*+1)^e` registers), and the partition function at the factors of `rem:bond-two` over `ℤ`:
  the number of list edge colourings.

## Models and deviations

1. Model A for the weighted rows, model B for the unweighted ones. In model B the content is the
   time and register bound of a program that computes the partition function of the encoding as
   an identity in the constraint values (it cannot depend on them), plus the identity of the
   encoding (the coefficients are the counts). The ring over which the paper runs these programs
   (`ℤ/2^{n+1}`, `𝕋_{ν,D}` with `ν, D` polynomial in `n`) has elements of polynomially many bits,
   so a register bound polynomial in `h` (resp. `ℓ*`, `n`) is the space bound of
   `prop:space`(`it:space-ring`) and of `it:space-costs` (no `W` in these rows). Reading the
   coefficients is not charged.
2. Rows (S): the hypothesis "at most `An` clauses (sets) of more than `k` literals (elements)"
   counts list lengths after `List.dedup` for the hitting sets (sets given as lists); for the
   formulas of `CorWideLinLogW` it counts literal occurrences (`cl.length`). The paper's bound
   `A(n + L)` with `L = n` (one unary weight constraint per variable) is `A n` up to the constant.
   Dominating Set: every closed neighbourhood is a clause, so `A = 1` for any `k`; the total
   version uses open neighbourhoods (an isolated vertex has no total dominating set: an empty
   clause). The time bound `c 2^{δ p} (pW + 2)^c` has `c` after `δ` (also for the exponent of
   `pW + 2`, as `RingCSPSpecCosts`, deviation 1). Repeated literals and repeated sets count towards
   the long clauses (sets), which only weakens the statements. The bounds of model A have no
   factor for the size of the instance (the paper allows a polynomial in it): the non-uniform
   program text absorbs it, as in phase 2 (for instance, at most `(n+1)^k` distinct short sets
   remain after removing duplicates). Weights may be `0`.
3. Vertex Cover by `h`: the half-integral optimum `x : Fin n → Fin 3` (`0, 1/2, 1` as `0, 1, 2`)
   is minimal among the half-integral feasible points (`HalfOpt`); it is computable in
   polynomial time (bipartite matching), which the register model does not charge, and the
   program text may depend on it (this is the only dependence on the weights other than the
   queries). The paper's linear program has a half-integral optimum, which is then optimal among
   half-integral points as well, so the hypothesis is the paper's. Weights are positive
   integers (no upper bound `W`; the queries see the capped weights `min(w, h+1)`). The time
   bound `linBound c h 1 h` is `2^{O(h log log h/√log h)}`; the paper's additional polynomial
   in the input size is the free computation of `x` and of the kernel. Loops `(v, v)` are allowed
   (they force `x_v = 1`). The cost and space conjuncts hold for every `x` (for an `x` that is
   not optimal for any `w` the program may be empty). The kernel bound `vcN x ≤ 2h` is stated.
4. Independent Set / Dominating Set with maximum degree `Δ`: graphs are lists of edges between
   distinct vertices (repeated edges allowed, counted in the degree). The route is
   `cor:small-width`(`it:sw-bounded`) on the encoding shape (one unary constraint per vertex, one
   constraint per edge, resp. per closed neighbourhood), which gives `2^{O_Δ(h/√log h)}` after
   the kernel. The paper names "the sparse bound for the rows (K) and (S)"
   (`cor:linear-constraints`(`it:linear-sparse`)); both give this bound. The decision is read
   off the coefficients (size `≥ h`, resp. `≤ h`), which is stated. The program depends only on
   the shape, so for fixed `(n, E)` its time bound holds at the least admissible `h`, about
   `n/(Δ+1)`: a bound in `n/(Δ+1)`, as the paper's "we may assume `n ≤ (Δ+1)h`". The case
   `n = 0` is excluded from the program conjunct (an empty shape is not reduced).
5. Circuit CSPs: reduced shapes with `S.n ≥ 2` (a variable in no scope doubles the count, an
   empty scope multiplies by a constant), as `RingCSPSpecSpace4.CorLargeConstraintsSpace` (the constant `a` of the total size
   `≤ a n` quantified before the instance); the count is exact modulo `2^{n+1}` as the count is
   at most `2^n`.
6. List edge colourings: edges between distinct vertices (no loops), every list nonempty and
   `m ≥ 1` (hypotheses: an empty list gives the count `0`, `m = 0` the count `1`; these trivial
   cases are not stated). The vertex–colour constraints are
   those with a nonempty scope. The matrix-product order of a scope is the order of
   `Finset.toList` (any order works for "exactly one" and "at most one").
7. Not stated here: the last row of `tab:further` (as `RingCSPSpecSpaceLogW`, deviation 7); the rows
   (G) Max-SAT and (K) Partial Max-`k`-SAT (another phase); `prop:space`(`it:space-ring`) for the
   rows of phases 2 and 3 over `𝕋^s_{ν,D}`.
-/
module

public import RingCSP.SpecSpaceLogW2
public import RingCSP.SpecSpace4

@[expose] public section

namespace RingCSPSpecSpaceLogW3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2
  RingCSPSpecWRate

/-! ## Model A: `cor:costs` with linear weights, and the rows (S) -/

/-- The time bound `c 2^{δ n} (nW + 2)^c` of the sparsification rows. -/
noncomputable def sBound (c δ : ℝ) (n W : ℕ) : ℝ :=
  c * (2 : ℝ) ^ (δ * n) * ((n : ℝ) * W + 2) ^ c

/-- The number of clauses of `F` with more than `k` literals. -/
def longCount {n : ℕ} (k : ℕ) (F : Clauses n) : ℕ :=
  (F.filter fun cl => decide (k < cl.length)).length

/-- `cor:costs` for a CNF formula with at most `A n` long clauses and one weight constraint
`t^{w(i) x_i}` per variable (the form the rows (S) use): for every `a ≤ n W` a register program
over `𝔾_{2,n+1,β}`, `β = betaFor 1 (nW)`, whose register `0` ends with the image of
`u ∈ ℤ/2^{n+1}`, `u.val` the number of satisfying assignments of weight `a`; total bit cost
`≤ sBound c δ n W`, space `≤ logSpace c n 1 W`. -/
def CorWideLinLogW : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ A : ℕ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
    ∃ Alg : (n W : ℕ) → Clauses n → ℕ → List (RInstr (KQ n W)),
    ∀ (n W : ℕ) (F : Clauses n), 1 ≤ W → longCount k F ≤ A * n →
      (∀ (w : Fin n → Fin (W + 1)) (f : Polynomial ℤ), IsGaloisModulus 2 (betaFor 1 (n * W)) f →
        ∀ a : ℕ, a ≤ n * W →
        ∃ u : ZMod (2 ^ (n + 1)),
          algebraMap (ZMod (2 ^ (n + 1))) (GalRing 2 (n + 1) f) u =
            rrun (kOracleG w (n + 1) (betaFor 1 (n * W)) f) (Alg n W F a) 0 ∧
          u.val = moCount F w a) ∧
      (∑ a ∈ Finset.range (n * W + 1),
          ((gCost (n + 1) (betaFor 1 (n * W)) (Alg n W F a) : ℕ) : ℝ)) ≤ sBound c δ n W ∧
      ∀ a : ℕ, a ≤ n * W →
        ((gSpace (n + 1) (betaFor 1 (n * W)) (Alg n W F a) : ℕ) : ℝ) ≤ logSpace c n 1 W

/-- The three dominating set problems of the first (S) row. -/
inductive DProb where
  | dom
  | indep
  | total

/-- `X` is a dominating set, an independent dominating set, or a total dominating set of `G`. -/
def DProb.Holds {n : ℕ} (G : SimpleGraph (Fin n)) : DProb → Finset (Fin n) → Prop
  | .dom, X => ∀ v, v ∈ X ∨ ∃ u ∈ X, G.Adj u v
  | .indep, X => (∀ v, v ∈ X ∨ ∃ u ∈ X, G.Adj u v) ∧ ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v
  | .total, X => ∀ v, ∃ u ∈ X, G.Adj u v

/-- The number of solutions of weight `a`. -/
noncomputable def dCount {n W : ℕ} (G : SimpleGraph (Fin n)) (P : DProb)
    (w : Fin n → Fin (W + 1)) (a : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun X : Finset (Fin n) => P.Holds G X ∧ wSum w X = a).card

/-- Row (S) Dominating Set, also independent and total, with vertex weights, the number of
solutions of each weight `a ≤ n W`: programs over `𝔾_{2,n+1,β}`, `β = betaFor 1 (nW)`, time
`sBound c δ n W`, space `logSpace c n 1 W`, `c` after `δ`. -/
def TabSDomLogW : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
    ∃ A : (n W : ℕ) → SimpleGraph (Fin n) → DProb → ℕ → List (RInstr (KQ n W)),
    ∀ (n W : ℕ) (G : SimpleGraph (Fin n)) (P : DProb), 1 ≤ W →
      (∀ (w : Fin n → Fin (W + 1)) (f : Polynomial ℤ), IsGaloisModulus 2 (betaFor 1 (n * W)) f →
        ∀ a : ℕ, a ≤ n * W →
        ∃ u : ZMod (2 ^ (n + 1)),
          algebraMap (ZMod (2 ^ (n + 1))) (GalRing 2 (n + 1) f) u =
            rrun (kOracleG w (n + 1) (betaFor 1 (n * W)) f) (A n W G P a) 0 ∧
          u.val = dCount G P w a) ∧
      (∑ a ∈ Finset.range (n * W + 1),
          ((gCost (n + 1) (betaFor 1 (n * W)) (A n W G P a) : ℕ) : ℝ)) ≤ sBound c δ n W ∧
      ∀ a : ℕ, a ≤ n * W →
        ((gSpace (n + 1) (betaFor 1 (n * W)) (A n W G P a) : ℕ) : ℝ) ≤ logSpace c n 1 W

/-- Row (S) Hitting Set with element weights and at most `A n` sets of more than `k` (distinct)
elements, the number of hitting sets of each weight `a ≤ n W` (`hsCount`). -/
def TabSHittingLogW : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ A : ℕ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
    ∃ Alg : (n W : ℕ) → List (List (Fin n)) → ℕ → List (RInstr (KQ n W)),
    ∀ (n W : ℕ) (Fs : List (List (Fin n))), 1 ≤ W →
      (Fs.filter fun s => decide (k < s.dedup.length)).length ≤ A * n →
      (∀ (w : Fin n → Fin (W + 1)) (f : Polynomial ℤ), IsGaloisModulus 2 (betaFor 1 (n * W)) f →
        ∀ a : ℕ, a ≤ n * W →
        ∃ u : ZMod (2 ^ (n + 1)),
          algebraMap (ZMod (2 ^ (n + 1))) (GalRing 2 (n + 1) f) u =
            rrun (kOracleG w (n + 1) (betaFor 1 (n * W)) f) (Alg n W Fs a) 0 ∧
          u.val = hsCount Fs w a) ∧
      (∑ a ∈ Finset.range (n * W + 1),
          ((gCost (n + 1) (betaFor 1 (n * W)) (Alg n W Fs a) : ℕ) : ℝ)) ≤ sBound c δ n W ∧
      ∀ a : ℕ, a ≤ n * W →
        ((gSpace (n + 1) (betaFor 1 (n * W)) (Alg n W Fs a) : ℕ) : ℝ) ≤ logSpace c n 1 W

/-- The number of covers `X ⊆ {0, …, m−1}` (`⋃_{j ∈ X} S_j` is every element) of weight `a`. -/
noncomputable def scCount {m n W : ℕ} (Sets : Fin m → Finset (Fin n)) (w : Fin m → Fin (W + 1))
    (a : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun X : Finset (Fin m) =>
    (∀ e : Fin n, ∃ j ∈ X, e ∈ Sets j) ∧ wSum w X = a).card

/-- Row (S) Set Cover with set weights and at most `A m` elements, the number of covers of each
weight `a ≤ m W`: one Boolean variable per set, programs over `𝔾_{2,m+1,β}`,
`β = betaFor 1 (mW)`, time `sBound c δ m W`, space `logSpace c m 1 W`. -/
def TabSSetCoverLogW : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
    ∃ Alg : (m n W : ℕ) → (Fin m → Finset (Fin n)) → ℕ → List (RInstr (KQ m W)),
    ∀ (m n W : ℕ) (Sets : Fin m → Finset (Fin n)), 1 ≤ W → n ≤ A * m →
      (∀ (w : Fin m → Fin (W + 1)) (f : Polynomial ℤ), IsGaloisModulus 2 (betaFor 1 (m * W)) f →
        ∀ a : ℕ, a ≤ m * W →
        ∃ u : ZMod (2 ^ (m + 1)),
          algebraMap (ZMod (2 ^ (m + 1))) (GalRing 2 (m + 1) f) u =
            rrun (kOracleG w (m + 1) (betaFor 1 (m * W)) f) (Alg m n W Sets a) 0 ∧
          u.val = scCount Sets w a) ∧
      (∑ a ∈ Finset.range (m * W + 1),
          ((gCost (m + 1) (betaFor 1 (m * W)) (Alg m n W Sets a) : ℕ) : ℝ)) ≤ sBound c δ m W ∧
      ∀ a : ℕ, a ≤ m * W →
        ((gSpace (m + 1) (betaFor 1 (m * W)) (Alg m n W Sets a) : ℕ) : ℝ) ≤ logSpace c m 1 W

/-! ## Model A: Vertex Cover by the weight `h` of the cover (`tab:further`) -/

/-- `x : Fin n → Fin 3` (the values `0, 1/2, 1` as `0, 1, 2`) is feasible for the edges `E`:
`x_u + x_v ≥ 1` on every edge. -/
def HalfFeasible {n : ℕ} (E : List (Fin n × Fin n)) (x : Fin n → Fin 3) : Prop :=
  ∀ e ∈ E, 2 ≤ (x e.1 : ℕ) + (x e.2 : ℕ)

/-- Twice the value `Σ_v w(v) x_v` of `x`. -/
def halfVal {n : ℕ} (w : Fin n → ℕ) (x : Fin n → Fin 3) : ℕ := ∑ v, w v * (x v : ℕ)

/-- `x` is a least half-integral feasible point (the half-integral optimum of the linear program
of Nemhauser and Trotter). -/
def HalfOpt {n : ℕ} (E : List (Fin n × Fin n)) (w : Fin n → ℕ) (x : Fin n → Fin 3) : Prop :=
  HalfFeasible E x ∧ ∀ y : Fin n → Fin 3, HalfFeasible E y → halfVal w x ≤ halfVal w y

/-- The number `n''` of vertices with `x_v ≥ 1/2`. -/
def vcN {n : ℕ} (x : Fin n → Fin 3) : ℕ := (Finset.univ.filter fun v => x v ≠ 0).card

/-- The capped weights `min(w, h + 1)`. -/
def capW {n : ℕ} (h : ℕ) (w : Fin n → ℕ) : Fin n → Fin (h + 2) :=
  fun v => ⟨min (w v) (h + 1), by omega⟩

/-- `C` is a vertex cover of the edges `E`. -/
def IsVC {n : ℕ} (E : List (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C

/-- The Vertex Cover row of `tab:further` (positive integer vertex weights, decision, parameter the
weight bound `h`): for the graph, `h ≥ 1` and a half-integral optimum `x`, a list of runs over
`𝔾_{2,ν,β}` (`ν = vcN x + 1`, `β = betaFor 1 (vcN x · (h+1))`) reading the capped weights through
the queries of `kOracleG`; some run ends nonzero (`outMin ≠ ⊤`) iff a vertex cover of weight
`≤ h` exists; total cost `≤ linBound c h 1 h`, space `≤ logSpace c h 1 h`; and the kernel bound
of Nemhauser and Trotter: if a cover of weight `≤ h` exists, at most `2h` vertices have
`x_v ≥ 1/2`. -/
def TabFVertexCoverLogW : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∃ A : (n h : ℕ) → List (Fin n × Fin n) → (Fin n → Fin 3) → QAlg (KQ n (h + 1)),
    ∀ (n h : ℕ) (E : List (Fin n × Fin n)) (x : Fin n → Fin 3), 1 ≤ h →
      (∀ (w : Fin n → ℕ), (∀ v, 1 ≤ w v) → HalfOpt E w x →
        (∃ C : Finset (Fin n), IsVC E C ∧ ∑ v ∈ C, w v ≤ h) → vcN x ≤ 2 * h) ∧
      (∀ (w : Fin n → ℕ), (∀ v, 1 ≤ w v) → HalfOpt E w x →
        ∀ f : Polynomial ℤ, IsGaloisModulus 2 (betaFor 1 (vcN x * (h + 1))) f →
          ((A n h E x).outMin
              (kOracleG (capW h w) (vcN x + 1) (betaFor 1 (vcN x * (h + 1))) f) ≠ ⊤ ↔
            ∃ C : Finset (Fin n), IsVC E C ∧ ∑ v ∈ C, w v ≤ h)) ∧
      (((A n h E x).cost (vcN x + 1) (betaFor 1 (vcN x * (h + 1))) : ℕ) : ℝ) ≤ linBound c h 1 h ∧
      (((A n h E x).space (vcN x + 1) (betaFor 1 (vcN x * (h + 1))) : ℕ) : ℝ) ≤ logSpace c h 1 h

/-! ## Model B: Boolean shapes on `Fin n` -/

/-- The Boolean shape on the variables `Fin n` with the scopes `sc`. -/
def finShape (n : ℕ) (sc : List (Finset (Fin n))) : Shape where
  n := n
  m := sc.length
  dom := fun _ => 2
  dom_pos := fun _ => by norm_num
  scope := fun j => sc.get j

/-- The constraint functions of `finShape n sc` given by functions `vals j` of a full Boolean
assignment (each meant to depend only on the scope `sc j`; the local assignment is extended by
`false`). Missing entries of `vals` are `1`. -/
def finFns {R : Type} [CommRing R] (n : ℕ) (sc : List (Finset (Fin n)))
    (vals : List ((Fin n → Bool) → R)) : Fns (finShape n sc) R :=
  fun j y => (vals.getD j (fun _ => 1))
    (fun v => if hv : v ∈ sc.get j then decide ((y ⟨v, hv⟩ : ℕ) = 1) else false)

/-- The degree of `v` in the edge list `E` (repeated edges counted). -/
def edgeDeg {n : ℕ} (E : List (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (E.filter fun e => decide (e.1 = v ∨ e.2 = v)).length

/-- The scopes of the independent set encoding: `{v}` for every vertex, then `{u, v}` for every
edge. -/
def isScopes {n : ℕ} (E : List (Fin n × Fin n)) : List (Finset (Fin n)) :=
  (List.finRange n).map (fun v => {v}) ++ E.map (fun e => {e.1, e.2})

/-- The values over `ℤ[X]`: `X^{x_v}` at a vertex, `[¬(x_u ∧ x_v)]` at an edge. -/
noncomputable def isVals {n : ℕ} (E : List (Fin n × Fin n)) :
    List ((Fin n → Bool) → Polynomial ℤ) :=
  (List.finRange n).map (fun v x => if x v then Polynomial.X else 1) ++
    E.map (fun e x => if x e.1 && x e.2 then 0 else 1)

/-- `X` is independent in `E`. -/
def IndepIn {n : ℕ} (E : List (Fin n × Fin n)) (X : Finset (Fin n)) : Prop :=
  ∀ e ∈ E, ¬ (e.1 ∈ X ∧ e.2 ∈ X)

/-- The number of independent sets of size `k`. -/
noncomputable def isCount {n : ℕ} (E : List (Fin n × Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun X : Finset (Fin n) => IndepIn E X ∧ X.card = k).card

/-- The Independent Set row of `tab:further` (size at least `h`, maximum degree `Δ`): the kernel
(`n ≥ (Δ+1) h` gives an independent set of size `h`), the program for the encoding shape when
`n < (Δ+1) h` (time `2^{c h/√log₂(2+h)}`, `a (h+1)^e` registers, over every ring), and the
coefficients of its partition function at `isVals` over `ℤ[X]`, which decide the row. -/
def TabFIndSetDegLogW : Prop :=
  ∀ Δ : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ (a e : ℕ) (A : RAlg),
    ∀ (n : ℕ) (E : List (Fin n × Fin n)) (h : ℕ), 1 ≤ h → (∀ ed ∈ E, ed.1 ≠ ed.2) →
      (∀ v, edgeDeg E v ≤ Δ) →
      ((Δ + 1) * h ≤ n → ∃ X : Finset (Fin n), IndepIn E X ∧ X.card = h) ∧
      (1 ≤ n → n < (Δ + 1) * h →
        RComputesWithin A (finShape n (isScopes E))
          ((2 : ℝ) ^ (c * h / Real.sqrt (Real.logb 2 (2 + h)))) ((a : ℝ) * ((h : ℝ) + 1) ^ e)) ∧
      (∀ k : ℕ, (partitionFn (finShape n (isScopes E)) (Polynomial ℤ)
          (finFns n (isScopes E) (isVals E))).coeff k = isCount E k) ∧
      ((∃ X : Finset (Fin n), IndepIn E X ∧ h ≤ X.card) ↔ ∃ k, h ≤ k ∧ isCount E k ≠ 0)

/-- The closed neighbourhood `N[v]` in the edge list `E`. -/
def closedNbhd {n : ℕ} (E : List (Fin n × Fin n)) (v : Fin n) : Finset (Fin n) :=
  insert v ((E.filterMap fun e =>
    if e.1 = v then some e.2 else if e.2 = v then some e.1 else none).toFinset)

/-- The scopes of the dominating set encoding: `{v}` for every vertex, then `N[v]` for every
vertex. -/
def dsScopes {n : ℕ} (E : List (Fin n × Fin n)) : List (Finset (Fin n)) :=
  (List.finRange n).map (fun v => {v}) ++ (List.finRange n).map (closedNbhd E)

/-- The values over `ℤ[X]`: `X^{x_v}` at a vertex, `[∃ u ∈ N[v], x_u]` at a neighbourhood. -/
noncomputable def dsVals {n : ℕ} (E : List (Fin n × Fin n)) :
    List ((Fin n → Bool) → Polynomial ℤ) :=
  (List.finRange n).map (fun v x => if x v then Polynomial.X else 1) ++
    (List.finRange n).map (fun v x => if ∃ u ∈ closedNbhd E v, x u = true then 1 else 0)

/-- `X` dominates `E` (every vertex is in `X` or has a neighbour in `X`). -/
def DomIn {n : ℕ} (E : List (Fin n × Fin n)) (X : Finset (Fin n)) : Prop :=
  ∀ v, ∃ u ∈ closedNbhd E v, u ∈ X

/-- The number of dominating sets of size `k`. -/
noncomputable def dsCount {n : ℕ} (E : List (Fin n × Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun X : Finset (Fin n) => DomIn E X ∧ X.card = k).card

/-- The Dominating Set row of `tab:further` (size at most `h`, maximum degree `Δ`): the kernel
(`n > (Δ+1) h` leaves no dominating set of size `≤ h`), the program for the encoding shape when
`n ≤ (Δ+1) h`, and the coefficients of its partition function at `dsVals` over `ℤ[X]`, which decide the row. -/
def TabFDomSetDegLogW : Prop :=
  ∀ Δ : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ (a e : ℕ) (A : RAlg),
    ∀ (n : ℕ) (E : List (Fin n × Fin n)) (h : ℕ), 1 ≤ h → (∀ ed ∈ E, ed.1 ≠ ed.2) →
      (∀ v, edgeDeg E v ≤ Δ) →
      ((Δ + 1) * h < n → ∀ X : Finset (Fin n), DomIn E X → h < X.card) ∧
      (1 ≤ n → n ≤ (Δ + 1) * h →
        RComputesWithin A (finShape n (dsScopes E))
          ((2 : ℝ) ^ (c * h / Real.sqrt (Real.logb 2 (2 + h)))) ((a : ℝ) * ((h : ℝ) + 1) ^ e)) ∧
      (∀ k : ℕ, (partitionFn (finShape n (dsScopes E)) (Polynomial ℤ)
          (finFns n (dsScopes E) (dsVals E))).coeff k = dsCount E k) ∧
      ((∃ X : Finset (Fin n), DomIn E X ∧ X.card ≤ h) ↔ ∃ k, k ≤ h ∧ dsCount E k ≠ 0)

/-! ## Model B: CSPs with circuit constraints (`tab:further`) -/

/-- The number of satisfying assignments of a shape with `{0,1}`-valued constraints `g`. -/
noncomputable def satCountS (S : Shape) (g : (c : Fin S.m) → S.Assign (S.scope c) → Bool) : ℕ :=
  (Finset.univ.filter fun φ : S.FullAssign => ∀ c, g c (fun x => φ x) = true).card

/-- The circuit CSP row of `tab:further`: `cor:large-constraints` at `α = 1/10` for Boolean
shapes on `n ≥ 2` variables with scopes of size `≤ n^{9/10}` and total size `≤ a n` (time
`2^{C a n/√((1/10) log₂ n)}`, `a' (L+1)^e` registers), and the count of satisfying assignments read
off over `ℤ/2^{n+1}` at the `{0,1}` values of the constraints (the circuits). -/
def TabFCircuitCspLogW : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ (a' e : ℕ) (A : RAlg), ∀ a : ℝ, 1 ≤ a →
    ∀ S : Shape, 2 ≤ S.n → S.Reduced → (∀ x, S.dom x = 2) →
      ((∑ j, (S.scope j).card : ℕ) : ℝ) ≤ a * S.n →
      (∀ j, ((S.scope j).card : ℝ) ≤ (S.n : ℝ) ^ ((9 : ℝ) / 10)) →
      RComputesWithin A S ((2 : ℝ) ^ (C * a * S.n / Real.sqrt ((1 / 10) * Real.logb 2 S.n)))
        ((a' : ℝ) * (S.totalWidth + 1) ^ e) ∧
      ∀ g : (c : Fin S.m) → S.Assign (S.scope c) → Bool,
        (partitionFn S (ZMod (2 ^ (S.n + 1))) (fun c y => if g c y then 1 else 0)).val =
          satCountS S g

/-! ## Model B: the number of list edge colourings (`tab:further`) -/

section ListEdge

variable {n m : ℕ}

/-- The variables `x_{e,c}`, `c ∈ L_e`. -/
abbrev LVar (L : Fin m → Finset ℕ) : Type := Σ j : Fin m, {c : ℕ // c ∈ L j}

/-- The scope of edge `j`: its variables. -/
def edgeScope (L : Fin m → Finset ℕ) (j : Fin m) : Finset (LVar L) :=
  Finset.univ.filter fun z => z.1 = j

/-- The scope of vertex `v` and colour `c`: the variables `x_{e,c}` of the edges `e` at `v`. -/
def vcScope (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ) (v : Fin n) (c : ℕ) :
    Finset (LVar L) :=
  Finset.univ.filter fun z => ((E z.1).1 = v ∨ (E z.1).2 = v) ∧ z.2.1 = c

/-- All colours. -/
def allColours (L : Fin m → Finset ℕ) : Finset ℕ := Finset.univ.biUnion L

/-- The scopes in order: the edges, then the nonempty vertex–colour scopes. -/
noncomputable def lecScopes (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ) :
    List (Finset (LVar L)) :=
  (List.finRange m).map (edgeScope L) ++
    (((Finset.univ ×ˢ allColours L).toList.map fun vc => vcScope E L vc.1 vc.2).filter
      fun s => decide s.Nonempty)

/-- The Boolean shape on the variables `LVar L` (numbered by `Fintype.equivFin`). -/
noncomputable def lecShape (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ) : Shape where
  n := Fintype.card (LVar L)
  m := (lecScopes E L).length
  dom := fun _ => 2
  dom_pos := fun _ => by norm_num
  scope := fun j => ((lecScopes E L).get j).map (Fintype.equivFin (LVar L)).toEmbedding

/-- The matrix-product shape: each scope in the order of `Finset.toList`, bond dimension `2`. -/
noncomputable def lecMPS (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ) : MPSShape where
  S := lecShape E L
  ord := fun j => (lecShape E L).scope j |>.toList
  ord_nodup := fun _ => Finset.nodup_toList _
  ord_scope := fun _ => Finset.toList_toFinset _
  p := 2

/-- The factors of `rem:bond-two` for "exactly one" (`eo = true`) and "at most one"
(`eo = false`) at position `i` of `r`, left bond `a`, value `y`, right bond `b`: the bond counts
the ones seen so far (`0` at the left end); the last factor tests the final count. -/
def bondTwo (eo : Bool) (r i a y b : ℕ) : ℤ :=
  let s := (if i = 0 then 0 else a) + y
  if i + 1 = r then (if (eo && decide (s = 1)) || (!eo && decide (s ≤ 1)) then 1 else 0)
  else if b = s ∧ s ≤ 1 then 1 else 0

/-- The factors of the encoding: "exactly one" on the edge scopes (the first `m` constraints),
"at most one" on the others. -/
noncomputable def lecFactors (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ) :
    (lecMPS E L).Query → ℤ :=
  fun q => bondTwo (decide (q.1.val < m)) ((lecMPS E L).arity q.1) q.2.1.val q.2.2.1.val
    q.2.2.2.1.val q.2.2.2.2.val

/-- `ℓ* = Σ_e |L_e|`. -/
def lStar (L : Fin m → Finset ℕ) : ℕ := ∑ j, (L j).card

/-- The number of proper list edge colourings: `col e ∈ L_e`, and edges with a common end get
different colours. -/
noncomputable def lecCount (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ) : ℕ := by
  classical
  exact ((Fintype.piFinset fun j => L j).filter fun col : Fin m → ℕ =>
    ∀ i j : Fin m, i ≠ j → ((E i).1 = (E j).1 ∨ (E i).1 = (E j).2 ∨ (E i).2 = (E j).1 ∨
      (E i).2 = (E j).2) → col i ≠ col j).card

/-- The list edge colouring row of `tab:further`: the program of
`cor:small-width`(`it:sw-structured`) for the matrix-product shape of the encoding (time
`2^{c ℓ*/√log₂(2+ℓ*)}`, `a (ℓ*+1)^e` registers, over every ring and all factors), and its
partition function at the factors of `rem:bond-two` over `ℤ` is the number of colourings. -/
def TabFListEdgeColLogW : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ (a e : ℕ) (A : MPSRAlg),
    ∀ (n m : ℕ) (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ), 1 ≤ m →
      (∀ j, (E j).1 ≠ (E j).2) → (∀ j, (L j).Nonempty) →
      RProgWithin (A (lecMPS E L)) (fun R _ h => (lecMPS E L).partitionFn R h)
        ((2 : ℝ) ^ (c * lStar L / Real.sqrt (Real.logb 2 (2 + lStar L))))
        ((a : ℝ) * ((lStar L : ℝ) + 1) ^ e) ∧
      (lecMPS E L).partitionFn ℤ (lecFactors E L) = lecCount E L

end ListEdge

end RingCSPSpecSpaceLogW3
