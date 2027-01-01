/-
Ring CSP paper, Lean specification: `cor:chromatic` on single-tape Turing machines (statement only,
no proof). TIME PART ONLY (see deviation 1).

Paper `cor:chromatic`: the chromatic number of a graph with `m` edges can be computed
deterministically in polynomial space and time `2^{O(m log log m/√log m)}`. The proof removes the
isolated vertices (`n ≤ 2m`) and decides `q`-colourability for `q = 1, 2, …`: for
`q ≤ q₀ = ⌈√log m⌉` by counting the proper `q`-colourings with `thm:rcsp-sqrt` over `ℤ/2^N`
(total width `2m log q`, largest constraint width `2 log q`); for `q > q₀` on the `q`-core (vertices
of degree `< q` deleted one at a time; the core has fewer than `2m/q` vertices), with the
inclusion–exclusion algorithm of Björklund, Husfeldt and Koivisto.

Model. As `cor:boolean` in `RingCSPSpecGroup3.lean` and `cor:value` in `RingCSPSpecValue.lean`: a Cslib
single-tape Turing machine, every step counts, ONE machine for all graphs. Input and output are
binary words written in the tape alphabet `Γ` through an injective map `enc : Bool → Γ`.

Graphs (`Graph`). The vertices are `0, …, n − 1`; the edges are a list of pairs `(u, v)` with
`u ≠ v`, `u, v < n`, and no unordered pair listed twice (`WellFormed`); so `m = |E|` is the number
of edges of a simple graph. A proper `q`-colouring is any `φ : ℕ → ℕ` with `φ x < q` for `x < n`
and `φ u ≠ φ v` for every edge; `chrom` is the least `q` with a proper `q`-colouring (`sInf`; it
exists for well-formed graphs, e.g. `q = n`). The empty graph (`n = 0`) has chromatic number 0, a
graph with vertices and no edges has chromatic number 1.

Encoding (with `encNats`, a self-delimiting binary code of numbers: `true, b` per bit, then
`false`): the input word is `encNats (n :: m :: u₁ :: v₁ :: … :: u_m :: v_m)`. Output: `natWord`
(`Nat.bits`) of the chromatic number, as in `cor:boolean` and `cor:value`.

Time bound (`chBound`): `c · ⌈2^{c₀ · chRate m}⌉ · (|input| + 1)^e` with
`chRate m = m · log₂ log₂ (4 + m) / √log₂ (4 + m)`.

Quantifiers: `∃ c₀ > 0, ∃ Γ M enc c e`. Nothing is fixed before the machine (the corollary has
no parameter).

Deviations from the paper statement.
1. Space is not stated in this file; the space bounds are stated in the files `RingCSPSpecSpace*.lean`.
2. The time is `2^{O(·)}` times a polynomial in the input length. A single-tape machine must read
   its input, whose length (`≈ m log n` bits, `n` written in binary) is not bounded by a function
   of `m`; for `n ≤ 2m` (no isolated vertices) the polynomial is `2^{O(log m)}` and is absorbed by
   `2^{O(m log log m/√log m)}`.
3. `log log m/√log m` is written `log₂ log₂ (4 + m)/√log₂ (4 + m)`, which is positive for all
   `m ≥ 0` and asymptotically equal to the paper's expression; logarithms are binary
   (`Real.logb 2`), as in the paper.
4. The constant `c₀` in the exponent is absolute; the factor `c` and the degree `e` too (there is
   no parameter).
5. Graphs are concrete: vertices `0, …, n − 1` with `n` in binary (isolated vertices are allowed
   and cost only `log n` input bits), edges as ordered pairs in any order and orientation, no
   loops, no repeated edges. Inputs that are not well formed are not constrained.
6. The proof route (planned, not part of the statement) differs from the paper for `q > q₀`:
   instead of the algorithm of Björklund, Husfeldt and Koivisto (time `O(2.2461^{n'})`) the planned
   machine tries all `q^{n'}` colourings of the `q`-core (`n' ≤ 2m/q`), which takes
   `2^{n' log q} ≤ 2^{2m log q/q} ≤ 2^{O(m log log m/√log m)}` steps since `log q/q` decreases
   for `q ≥ 3` and `q > q₀ ≥ √log m`. Both algorithms for the branch `q > q₀` are in polynomial
-/
module

public import RingCSP.SpecUniform

@[expose] public section

namespace RingCSPSpecChrom

open RingCSPSpec RingCSPSpecUniform

/-- A graph on the vertices `0, …, n − 1`, given by its list of edges. -/
structure Graph where
  n : ℕ
  E : List (ℕ × ℕ)

namespace Graph

variable (G : Graph)

/-- Edges between distinct vertices below `n`, no unordered pair listed twice. -/
def WellFormed : Prop :=
  (∀ e ∈ G.E, e.1 < G.n ∧ e.2 < G.n ∧ e.1 ≠ e.2) ∧
    (G.E.map fun e => (min e.1 e.2, max e.1 e.2)).Nodup

/-- `φ` is a proper colouring with the colours `0, …, q − 1`. -/
def IsColouring (q : ℕ) (φ : ℕ → ℕ) : Prop :=
  (∀ x, x < G.n → φ x < q) ∧ ∀ e ∈ G.E, φ e.1 ≠ φ e.2

/-- `G` is `q`-colourable. -/
def Colourable (q : ℕ) : Prop := ∃ φ : ℕ → ℕ, G.IsColouring q φ

/-- The chromatic number: the least `q` such that `G` is `q`-colourable. -/
noncomputable def chrom : ℕ := sInf {q : ℕ | G.Colourable q}

/-- The description of the graph as a list of numbers: `n`, `m`, then the edges. -/
def nats : List ℕ := [G.n, G.E.length] ++ (G.E.map fun e => [e.1, e.2]).flatten

end Graph

/-- The input word (before `enc`). -/
def chInput (G : Graph) : List Bool := encNats G.nats

/-- The rate `m · log₂ log₂ (4 + m) / √log₂ (4 + m)`. -/
noncomputable def chRate (m : ℕ) : ℝ :=
  (m : ℝ) * Real.logb 2 (Real.logb 2 (4 + (m : ℝ))) / Real.sqrt (Real.logb 2 (4 + (m : ℝ)))

/-- The time bound `c · ⌈2^{c₀ · chRate m}⌉ · (|input| + 1)^e`, `m` the number of edges. -/
noncomputable def chBound (c₀ : ℝ) (c e : ℕ) (G : Graph) : ℕ :=
  c * ⌈(2 : ℝ) ^ (c₀ * chRate G.E.length)⌉₊ * ((chInput G).length + 1) ^ e

/-- The machine `M`, on the input word of every well-formed graph `G`, halts within `T G` steps
with the binary word of the chromatic number of `G`. -/
def ComputesChromWithin {Γ : Type} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (T : Graph → ℕ) : Prop :=
  ∀ G : Graph, G.WellFormed →
    M.OutputsWithinTime ((chInput G).map enc) ((natWord G.chrom).map enc) (T G)

/-- Paper `cor:chromatic` (time part): one machine computes the chromatic number of a graph with
`m` edges within `c · ⌈2^{c₀ m log₂ log₂ (4+m)/√log₂ (4+m)}⌉ · (|input| + 1)^e` steps. The
polynomial-space part is not stated (see the header). -/
def CorChromatic : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧ ComputesChromWithin M enc (chBound c₀ c e)

end RingCSPSpecChrom
