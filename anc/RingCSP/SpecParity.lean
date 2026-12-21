/-
Ring CSP paper, Lean specification: `cor:parity-isolation` and the connected problems of
`tab:further` (statements only, no proofs).

## `cor:parity-isolation`

Paper: `k ≥ 2`, `b ≥ 1`, `W ≥ 0`; a set `V` of `n` elements with weights `w : V → {0,…,W}`, a
family `𝓕 ⊆ 2^V` and a `k`-CNF formula `F` on at most `b n` variables, among them `x_v` (`v ∈ V`),
such that for every `X ⊆ V` the number of satisfying assignments of `F` with `x_v = [v ∈ X]` is odd
iff `X ∈ 𝓕`. A randomised algorithm returns, in polynomial space and time
`2^{O_{k,b}(n log log n/√log n)} poly(W)`, an element of `ℤ ∪ {∞}` that is never less than
`w* = min_{X ∈ 𝓕} w(X)` (`∞` if `𝓕 = ∅`) and equals it with probability at least `1/2`; if `F` has
at most `b n` clauses, the time is `2^{O_{k,b}(n/√log n)} poly(W)`. Proof: random `ω(v) ∈ [2n]`,
`Z_C(F)` with the unary constraints `t^{((2n²+1)w(v)+ω(v)) x_v}` over `𝔽₂[t]/(t^{D+1})`,
`D = (2n²+1)(nW+1)`, via `cor:weighted-rate` (`ν = 1`) or `thm:rcsp-sqrt`; read off the least
block with a nonzero coefficient; isolation lemma.

## `cor:connected` (the paper)

Connected Dominating Set, Connected Vertex Cover, Node-Weighted Steiner Tree with `n` vertices and
weights in `{0,…,W}`: a randomised algorithm returning, in polynomial space and time
`2^{O(n log log n/√log n)} poly(W)`, a value never below the least weight of a solution and equal
to it with probability at least `1/2`; for graphs with `O(n)` edges in time
`2^{O(n/√log n)} poly(W)`. Proof: for each vertex `r`, the Cut&Count formula of Kundu et al. and
`cor:parity-isolation`; the least of the results.

## Model

Operations model of `RingCSPSpecWRate.lean` (Part A), with the bit costs of `RingCSPSpecProg.lean`:

* A *run* (`PProg n`) is a ring size `D`, a block length `B` and a straight-line program
  (`OInstr`) over the ring `𝔽₂[t]/(t^{D+1})` (`PRing D = TruncRing 1 1 D`). Its oracle (`DQ n`,
  `dOracle`) returns the indeterminate `t` and, for each `v`, the ring elements `t^{w(v)}` and
  `t^{ω(v)}` (each `D+1` bits, written from the binary numbers in time `poly(D)`; a query is charged
  `D+1`). The program may depend in any way on the Boolean
  data (the formula, resp. the graph and the problem, and `n`, `W`), but not on `w` or `ω`: these
  are read through the oracle only. Otherwise free bookkeeping would compute `w*` directly (see the
  header of `RingCSPSpecProg.lean`).
* The result of a run is fixed by the specification, not chosen by the algorithm: the `t`-adic
  order `ord(z)` of the last result `z` (the least `i ≤ D` with a nonzero coefficient of `t^i`,
  `∞` if `z = 0`), divided by `B` (rounded down). A free decoder would make the statement empty
  (the program could encode the inputs into `z`).
* An algorithm returns, for every input, a list of runs (`PAlg`); its output is the least result
  (`∞` for the empty list). For `cor:parity-isolation` one run suffices; `cor:connected` uses one run
  per vertex `r` (with the same random choices: the paper's runs are independent, but only one
  run needs to succeed), plus a constant run for the instances whose empty set is a solution.
* Cost (`PAlg.cost`): each run is executed as an Algolean program (`toProg`, `oModel`) with bit
  costs `(D+1)^2` per multiplication and `D+1` per other instruction or query (an element of the
  ring is `D+1` bits), plus `D+1` to read off the result.
* Randomness: the random choices are `ω : Fin n → Fin (2n)` (the paper's `{1,…,2n}`, shifted), and
  the probability is the uniform counting measure (`prob`, a rational number).

Formalised objects. A formula (`PInst n`) has `N` variables `Fin N` and clauses as lists of
literals `(x, b)` (as in `RingCSPSpecWRate.WRInst`); `x_v = xv v` for an injective `xv : Fin n → Fin N`.
`extCount I X` is the number of satisfying assignments with `x_v = [v ∈ X]`. Weights are natural
numbers `w : Fin n → ℕ` with `w v ≤ W`; `w* ∈ WithTop ℕ` (`⊤ = ∞`). Graphs are
`SimpleGraph (Fin n)` (decidability is classical: the programs are non-uniform, so no
computable adjacency is needed); the number of edges is `G.edgeSet.ncard`. A vertex set `X` is
connected if `X = ∅` or `G[X]` is connected (`ConnOn`).

Bounds: `rateLL n = n·log₂log₂(n+4)/√log₂(n+4)`, `rateS n = n/√log₂(n+4)` (the shift as in
`RingCSPSpecWRate.wrBound`); the time bounds are `c · 2^{c·rate n} · (W+1)^c`.

## Deviations from the paper

1. Time is read in the operations model with bit costs (as `RingCSPSpecProg.CorGenfunBit`): ring
   operations are charged by the bit size of the ring, the bookkeeping on the Boolean data is free
   and the programs are non-uniform. The weights and the random choices are read as the ring
   elements `t^{w(v)}`, `t^{ω(v)}`, one query each, charged `D+1`. The final comparison of the results of the runs is not charged
   separately (it is dominated by the `D+1` charged per result).
2. The decoder is fixed (`t`-adic order divided by `B`, `B` chosen by the algorithm), and the
   output is in `WithTop ℕ` (the weights are nonnegative, so the paper's integer is a natural
   number).
3. Space is not stated in this file; the space bounds are stated in the files `RingCSPSpecSpace*.lean`.
4. `cor:parity-isolation`, second bound: stated in the stronger form "for every `b'` there is `c'`
   such that formulas with at most `b' n` clauses take time `c' 2^{c'·rateS n}(W+1)^{c'}`" with the
   same algorithm (the paper's case is `b' = b`). `cor:connected` needs this form: its formula has
   `O(n + m)` clauses, so `b'` depends on the constant of `m = O(n)`.
5. `cor:connected`, "graphs with `O(n)` edges": for every `a` there is `c'` such that graphs with
   at most `a n` edges take time `c' 2^{c'·rateS n}(W+1)^{c'}`, with the same algorithm.
6. The empty vertex set counts as connected (the paper: "the empty set is a solution only for
   vertex covers of graphs without edges and for Steiner trees with `R = ∅`"; with `n = 0` it is
   also a connected dominating set).
7. The `O(·)` constants are explicit (`c` for given `k, b`; absolute for `cor:connected`), and the
   logarithms are `log₂(n+4)`. In `cor:parity-isolation` the bound `tBound c r W =
   c·2^{c r}(W+1)^c` lets the degree of the factor `poly(W)` depend on `k, b`, while the paper's
   `poly(W)` is absolute (`(W+1)^2` would suffice). `cor:connected` is unaffected (`c` absolute).
8. The decoder looks only at the coefficients of `t^i` with `i ≤ D` (`ordT` ranges over
   `i ≤ D`); `coefT z i` is independent of the representative only for `i ≤ D`, since in
   `PRing D = 𝔽₂[t]/(t^{D+1})` there are no higher coefficients.
-/
module

public import RingCSP.SpecWRate

@[expose] public section

namespace RingCSPSpecParity

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg Algolean.Algorithms

/-! ## The ring `𝔽₂[t]/(t^{D+1})` and the decoder -/

/-- The ring `𝔽₂[t]/(t^{D+1})` (`ZMod (2^1)` is `𝔽₂`). -/
abbrev PRing (D : ℕ) : Type := TruncRing 1 1 D

/-- The indeterminate `t`. -/
noncomputable def tT (D : ℕ) : PRing D := Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The coefficient of `t^i` (of a representative; independent of it for `i ≤ D`). -/
noncomputable def coefT {D : ℕ} (z : PRing D) (i : ℕ) : ZMod (2 ^ 1) :=
  (Classical.choose (Ideal.Quotient.mk_surjective z)).coeff (Finsupp.single 0 i)

/-- The `t`-adic order: the least `i ≤ D` with a nonzero coefficient of `t^i`, `⊤` if none. -/
noncomputable def ordT {D : ℕ} (z : PRing D) : WithTop ℕ := by
  classical
  exact ((Finset.range (D + 1)).filter (fun i => coefT z i ≠ 0)).min

/-! ## Oracle: `t`, the weights and the random choices as powers of `t` -/

/-- Oracle queries: the indeterminate `t`, the weight `t^{w(v)}`, the random choice `t^{ω(v)}`. -/
inductive DQ (n : ℕ) where
  | t
  | tw (v : Fin n)
  | tr (v : Fin n)

/-- The oracle of the weights `w` and the random choices `ω`, over `PRing D`. -/
noncomputable def dOracle {n : ℕ} (D : ℕ) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    DQ n → PRing D
  | .t => tT D
  | .tw v => tT D ^ w v
  | .tr v => tT D ^ (ω v : ℕ)

/-! ## Runs and algorithms -/

/-- A run: the ring size `D`, the block length `B` and a straight-line program. -/
structure PProg (n : ℕ) where
  D : ℕ
  B : ℕ
  prog : List (OInstr (DQ n))

/-- The result of a run: the order of its last result, divided by `B`. -/
noncomputable def PProg.result {n : ℕ} (p : PProg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    WithTop ℕ :=
  WithTop.map (fun i => i / p.B) (ordT ((runO (PRing p.D) (dOracle p.D w ω) p.prog).getLastD 0))

/-- The bit cost of a run: its program at costs `(D+1)^2` per multiplication and `D+1` per other
instruction, plus `D+1` for reading off the result. -/
noncomputable def PProg.cost {n : ℕ} (p : PProg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) : ℕ :=
  (toProg p.prog : Prog (OQ (DQ n) (PRing p.D)) (List (PRing p.D))).time
      (oModel (DQ n) (PRing p.D) (dOracle p.D w ω) ((p.D + 1) ^ 2) (p.D + 1)) + (p.D + 1)

/-- What an algorithm returns for one input: a list of runs. -/
abbrev PAlg (n : ℕ) : Type := List (PProg n)

/-- The output: the least result of the runs (`⊤` for no run). -/
noncomputable def PAlg.output {n : ℕ} (A : PAlg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    WithTop ℕ :=
  (A.map fun p => p.result w ω).foldr min ⊤

/-- The total cost of the runs. -/
noncomputable def PAlg.cost {n : ℕ} (A : PAlg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) : ℕ :=
  (A.map fun p => p.cost w ω).sum

/-- The probability of an event under uniform random choices `ω : Fin n → Fin (2n)`. -/
noncomputable def prob {n : ℕ} (E : (Fin n → Fin (2 * n)) → Prop) : ℚ := by
  classical
  exact ((Finset.univ.filter E).card : ℚ) / (Fintype.card (Fin n → Fin (2 * n)) : ℚ)

/-! ## Bounds -/

/-- `n · log₂log₂(n+4) / √log₂(n+4)`. -/
noncomputable def rateLL (n : ℕ) : ℝ :=
  (n : ℝ) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4))

/-- `n / √log₂(n+4)`. -/
noncomputable def rateS (n : ℕ) : ℝ := (n : ℝ) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4))

/-- `c · 2^{c·r} · (W+1)^c`. -/
noncomputable def tBound (c r : ℝ) (W : ℕ) : ℝ := c * (2 : ℝ) ^ (c * r) * ((W : ℝ) + 1) ^ c

/-! ## `cor:parity-isolation` -/

/-- A CNF formula on `N` variables with the variables `x_v = xv v` for `v ∈ Fin n`. -/
structure PInst (n : ℕ) where
  N : ℕ
  F : List (List (Fin N × Bool))
  xv : Fin n → Fin N
  xv_inj : Function.Injective xv

namespace PInst

variable {n : ℕ} (I : PInst n)

/-- The assignment `φ` satisfies the formula. -/
def Sat (φ : Fin I.N → Bool) : Prop := ∀ cl ∈ I.F, ∃ l ∈ cl, φ l.1 = l.2

/-- Every clause has at most `k` literals. -/
def IsKCNF (k : ℕ) : Prop := ∀ cl ∈ I.F, cl.length ≤ k

/-- The number of satisfying assignments with `x_v = [v ∈ X]` for all `v`. -/
noncomputable def extCount (X : Finset (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun φ : Fin I.N → Bool =>
    (∀ v, φ (I.xv v) = decide (v ∈ X)) ∧ I.Sat φ).card

end PInst

/-- `w(X) = Σ_{v ∈ X} w(v)`. -/
def wsum {n : ℕ} (w : Fin n → ℕ) (X : Finset (Fin n)) : ℕ := ∑ v ∈ X, w v

/-- `w* = min_{X ∈ 𝓕} w(X)`, `⊤` if `𝓕 = ∅`. -/
def wStar {n : ℕ} (𝓕 : Finset (Finset (Fin n))) (w : Fin n → ℕ) : WithTop ℕ :=
  𝓕.inf fun X => ((wsum w X : ℕ) : WithTop ℕ)

/-- Paper `cor:parity-isolation`. For all `k ≥ 2` and `b ≥ 1` there are `c > 0` and an algorithm
(runs depending on `n`, `W` and the formula only) such that for every formula `I` on at most `b n`
variables with clauses of at most `k` literals, every family `𝓕` given by the parities of
`extCount`, and all weights `w ≤ W`: the output is never below `w*`, equals `w*` with probability at
least `1/2`, and costs at most `c 2^{c·rateLL n}(W+1)^c`; and for every `b'` there is `c'` such that
the cost is at most `c' 2^{c'·rateS n}(W+1)^{c'}` when `I` has at most `b' n` clauses. -/
def CorParityIsolation : Prop :=
  ∀ k b : ℕ, 2 ≤ k → 1 ≤ b →
    ∃ c : ℝ, 0 < c ∧ ∃ A : (n W : ℕ) → PInst n → PAlg n,
      (∀ (n W : ℕ) (I : PInst n) (𝓕 : Finset (Finset (Fin n))) (w : Fin n → ℕ),
        I.IsKCNF k → I.N ≤ b * n → (∀ v, w v ≤ W) →
        (∀ X, Odd (I.extCount X) ↔ X ∈ 𝓕) →
        (∀ ω, wStar 𝓕 w ≤ (A n W I).output w ω) ∧
        1 / 2 ≤ prob (fun ω => (A n W I).output w ω = wStar 𝓕 w) ∧
        ∀ ω, ((A n W I).cost w ω : ℝ) ≤ tBound c (rateLL n) W) ∧
      ∀ b' : ℕ, ∃ c' : ℝ, 0 < c' ∧
        ∀ (n W : ℕ) (I : PInst n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)),
          I.IsKCNF k → I.N ≤ b * n → (∀ v, w v ≤ W) → I.F.length ≤ b' * n →
          ((A n W I).cost w ω : ℝ) ≤ tBound c' (rateS n) W

/-! ## `cor:connected` -/

/-- The three problems; the Steiner tree problem carries its terminals. -/
inductive ConnProb (n : ℕ) where
  | cds
  | cvc
  | steiner (R : Finset (Fin n))

/-- `X` induces a connected subgraph (the empty set counts as connected). -/
def ConnOn {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : Prop :=
  X = ∅ ∨ (G.induce (X : Set (Fin n))).Connected

/-- `X` is a solution: connected, and dominating, a vertex cover, or containing the terminals. -/
def IsSolution {n : ℕ} (G : SimpleGraph (Fin n)) : ConnProb n → Finset (Fin n) → Prop
  | .cds, X => ConnOn G X ∧ ∀ v, v ∈ X ∨ ∃ u ∈ X, G.Adj u v
  | .cvc, X => ConnOn G X ∧ ∀ u v, G.Adj u v → u ∈ X ∨ v ∈ X
  | .steiner R, X => ConnOn G X ∧ R ⊆ X

/-- The least weight of a solution, `⊤` if there is none. -/
noncomputable def optW {n : ℕ} (G : SimpleGraph (Fin n)) (p : ConnProb n) (w : Fin n → ℕ) :
    WithTop ℕ := by
  classical
  exact wStar (Finset.univ.filter (IsSolution G p)) w

/-- Paper `cor:connected`: there are `c > 0` and an algorithm (runs depending on `n`, `W`, the graph
and the problem only) such that for every graph on `n` vertices, every problem and all weights
`w ≤ W`, the output is never below the least weight of a solution, equals it with probability at
least `1/2`, and costs at most `c 2^{c·rateLL n}(W+1)^c`; and for every `a` there is `c'` such that
the cost is at most `c' 2^{c'·rateS n}(W+1)^{c'}` for graphs with at most `a n` edges. -/
def CorConnected : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : (n W : ℕ) → SimpleGraph (Fin n) → ConnProb n → PAlg n,
    (∀ (n W : ℕ) (G : SimpleGraph (Fin n)) (p : ConnProb n) (w : Fin n → ℕ), (∀ v, w v ≤ W) →
      (∀ ω, optW G p w ≤ (A n W G p).output w ω) ∧
      1 / 2 ≤ prob (fun ω => (A n W G p).output w ω = optW G p w) ∧
      ∀ ω, ((A n W G p).cost w ω : ℝ) ≤ tBound c (rateLL n) W) ∧
    ∀ a : ℕ, ∃ c' : ℝ, 0 < c' ∧
      ∀ (n W : ℕ) (G : SimpleGraph (Fin n)) (p : ConnProb n) (w : Fin n → ℕ)
        (ω : Fin n → Fin (2 * n)),
        (∀ v, w v ≤ W) → G.edgeSet.ncard ≤ a * n →
        ((A n W G p).cost w ω : ℝ) ≤ tBound c' (rateS n) W

end RingCSPSpecParity
