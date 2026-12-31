/-
Paper II (`../paper/main.tex`, statements unchanged since): draft
statements of batch 3 (section `sec:connected-applications`, environments 10 to 21 of DESIGN.md §4).

Statements only (`def … : Prop`) and the constructions they mention; no proofs. Tiers as in
`../../DESIGN.md` §2.4, `Batch1.lean` and `Batch2.lean`:
* **M** pure mathematics, stated exactly;
* **R** reduction correctness: the paper's construction (the instance of lem:vertex-encoding that
  the proof in the technical-report version of the paper builds; the journal's table
  `tab:enc-connected` summarises them) is defined explicitly, never existentially, and the statement
  asserts the identity "paper's count = post-processing of `Φ` of the instance", the hypotheses of
  lem:vertex-encoding for the instance (`VEOk`, or `WVEData.Ok` for part (iii)) and its parameters;
  the R statements are stated so that they combine with the proved `Batch2.LemVertexEncodingR` (and
  through it `Batch2.ThmComponentsR`);
* **T** running time against an abstract `TimeModel` (stated and frozen, not to be proved until a
  machine model instantiates `TimeModel`).

Environments of batch 3 and their statements.

| Label | Statements | Tier | Hypotheses of the T statement |
|---|---|---|---|
| cor:connected-sets | `CorConnectedSetsIR`, `CorConnectedSetsIIR`, `CorConnectedSetsI`, `CorConnectedSetsII` | R, R, T, T | (i) `TandonHyp`; (ii) `TandonHyp`, `LemVertexEncodingIIIT` |
| cor:sigma-rho | `CorSigmaRhoR`, `CorSigmaRho` | R, T | `LemVertexEncodingIIIT` |
| cor:class-counts | `CorClassCountsR`, `CorClassCounts` | R, T | `TandonHyp` |
| cor:connected-partitions | `CorConnectedPartitionsR`, `CorConnectedPartitions` | R, T | `TandonHyp`, `LemVertexEncodingIIIT` |
| thm:steiner-forest | `ThmSteinerForestR`, `ThmSteinerForest` | R, T | `TandonHyp` |
| cor:steiner-forest-edges | `CorSteinerForestEdgesR`, `CorSteinerForestEdges` | R, T | `TandonHyp` |
| cor:steiner-cost-values | `CorSteinerCostValuesR`, `CorSteinerCostValuesExpM`, `CorSteinerCostValuesII`, `CorSteinerCostValuesI` | R, M, M, T | `TandonHyp` |
| cor:oct | `CorOctR`, `CorOct` | R, T | `TandonHyp` |
| cor:connected-separators | `CorConnectedSeparatorsR`, `CorConnectedSeparators` | R, T | `TandonHyp` |
| cor:connected-local | `CorConnectedLocalR`, `CorConnectedLocal` | R, T | `TandonHyp`; `k ≥ 3` also `ThmTandonWidthT` |
| cor:connected-H-free | `CorConnectedHFreeR`, `CorConnectedHFree` | R, T | `TandonHyp`; `p ≥ 3` also `ThmTandonWidthT` |
| cor:sigma-rho-dense | `CorSigmaRhoDenseR`, `CorSigmaRhoDense` | R, T | `TandonHyp`; `D ≥ 2` also `ThmTandonWidthT` |

`LemVertexEncodingIIIT` (file `VertexEncodingWide.lean`) is a draft name for lem:vertex-encoding
(iii), which rests on cor:components-width and thm:tandon-width (batch 5). The bounds proved through
(iii) are: the first bound of cor:connected-sets (ii), both bounds of cor:sigma-rho, and the first
bound of the second number of cor:connected-partitions. Their T statements take
`LemVertexEncodingIIIT M` as a hypothesis; their R statements show that the instance is in the
family of `LemVertexEncodingIIIT` (`WVEData.Ok`), with the parameters the paper uses. The bounds
`ψ_k` go through lem:vertex-encoding (ii) for `k ≥ 3`, hence through thm:components-clauses and
`ThmTandonWidthT`, as in batch 2.

Deviations common to all statements of this file (each docstring lists its own).
1. Space bounds ("polynomial space") are out of scope (DESIGN.md §2.6).
2. `O(·)` is read with constants chosen after the fixed parameters (`C`, `k`, `r`, `p`, `D`, `𝓗`)
   and the encoding exponents, and before everything else (DESIGN.md §2.2); `2^{O(E)}` time is
   `TimeModel.WithinExp` (`2^{K(E+1)}`). `log` in `m/√log(2+m)` is `log₂`.
3. Graphs are `VGraph`s (simple graph on `Fin n` with decidable adjacency and vertex costs
   `κ : Fin n → ℕ`); costs are bounded by `n^C` for a fixed `C` (paper, Preliminaries, "Costs").
   Families of sets and lists of pairs are lists (repetition allowed in R; the T families require
   `Nodup` where the paper says "set" and the length matters).
4. Integer indices: `s, h, a` are integers (`ℤ`) as in the paper; indices recovered by interpolation
   (`i, j` of `e(U)`, `∂(U)`, crossing edges, `Σ d^D_U`) are natural numbers (for negative values the
   count is `0`). In T statements every index is restricted to the range where the count can be
   nonzero (as in `Batch2.veFamily`): otherwise reading a long index would exceed the time bound.
5. Interpolation uses `Batch1.nu` (the inverse of the matrix `(j^s)` with nodes `j ∈ [D+1]`): the
   coefficient of `j^i` of a polynomial `p` of degree `≤ D` is `Σ_{j ∈ [D+1]} ν_{i,j} p(j)`.
6. The R statements fix the paper's constructions. Graphs built by a construction (copies, unions,
   subdivisions) carry classical decidable adjacency (they are not inputs). Each docstring says
   where the construction differs from the paper's text (for example, empty classes or empty edge
   classes are handled by a constant constraint or by keeping a graph instead of being dropped).
7. Encoding bounds: a statement "`𝓘` has an encoding of length `S^{O(1)}`" for a construction is
   `∃ c, … encLen ≤ S^c`, stated under `1 ≤ n` (for `n = 0` the bound `S^c` can be `0`).
-/
import PaperII.Spec.VertexEncodingWide

namespace PaperII.Batch3

open RingCSPSpec PaperII.Batch1 PaperII.Batch2 PaperII.VEWide

/-! ## Common definitions -/

/-- A simple graph on `Fin n` with decidable adjacency and vertex costs. -/
structure VGraph where
  /-- Number of vertices. -/
  n : ℕ
  /-- The graph. -/
  G : SimpleGraph (Fin n)
  /-- Decidable adjacency (graphs are inputs). -/
  dec : DecidableRel G.Adj
  /-- Vertex costs. -/
  κ : Fin n → ℕ

attribute [instance] VGraph.dec

namespace VGraph

variable (X : VGraph)

/-- Number of edges `m`. -/
def m : ℕ := (edgeList X.G).length

/-- A binary encoding length: `n`, the adjacency matrix and the costs. -/
def len : ℕ := X.n + 1 + X.n ^ 2 + ∑ v, Nat.size (X.κ v)

/-- `e(U)`: the number of edges of `G[U]`. -/
def eIn (U : Finset (Fin X.n)) : ℕ := (edgeList X.G).countP fun e => decide (e.1 ∈ U ∧ e.2 ∈ U)

/-- `∂(U)`: the number of edges with exactly one end in `U`. -/
def bdry (U : Finset (Fin X.n)) : ℕ :=
  (edgeList X.G).countP fun e => decide ((e.1 ∈ U) ≠ (e.2 ∈ U))

/-- `G[U]` is connected (Mathlib's `Connected`, which includes nonemptiness). -/
def Conn (U : Finset (Fin X.n)) : Prop := (X.G.induce (U : Set (Fin X.n))).Connected

/-- The neighbourhood `N_G(v)`. -/
def nbhd (v : Fin X.n) : Finset (Fin X.n) := Finset.univ.filter (X.G.Adj v)

/-- The closed neighbourhood `N_G[v]`. -/
def closedNbhd (v : Fin X.n) : Finset (Fin X.n) := insert v (X.nbhd v)

/-- `U` is a dominating set. -/
def Dominating (U : Finset (Fin X.n)) : Prop := ∀ v, v ∈ U ∨ ∃ u ∈ U, X.G.Adj v u

/-- `U` is a vertex cover. -/
def VertexCover (U : Finset (Fin X.n)) : Prop := ∀ u v, X.G.Adj u v → u ∈ U ∨ v ∈ U

/-- The component RCSP instance with variables `x_v = v` (`Fin n`), the given constraints and clauses, and
the single graph `G` with vertex variables `x_v`. -/
def graphData (cons : List (BoolConstraint X.n ℚ)) (cl : List (Clause X.n)) : ComponentRCSPInstance 1 where
  I := ⟨X.n, cons⟩
  clauses := cl
  nv _ := X.n
  G _ := X.G
  dec _ := X.dec
  var _ v := v

end VGraph

/-- A Boolean constraint on the scope `s` whose value is a function `g` of the assignment, read on
all of `Fin nX` (`false` outside `s`). -/
def bcOf {nX : ℕ} (s : Finset (Fin nX)) (g : (Fin nX → Bool) → ℚ) : BoolConstraint nX ℚ :=
  ⟨s, fun b => g fun x => if h : x ∈ s then b ⟨x, h⟩ else false⟩

/-- A wide constraint on the Boolean scope `bs` and the auxiliary scope `as`, whose value is a
function `g` of the assignments, read on all variables (`false`, resp. `0`, outside the scope). -/
def wcOf {nX na : ℕ} {adom : Fin na → ℕ} (bs : Finset (Fin nX)) (as : Finset (Fin na))
    (g : (Fin nX → Bool) → (Fin na → ℕ) → ℚ) : WCons nX na adom :=
  ⟨bs, as, fun b a => g (fun x => if h : x ∈ bs then b ⟨x, h⟩ else false)
    (fun y => if h : y ∈ as then ((a ⟨y, h⟩ : Fin (adom y)) : ℕ) else 0)⟩

/-- The sets `{v}` for `v ∈ K`, in increasing order. -/
def singles {n : ℕ} (K : Finset (Fin n)) : List (Finset (Fin n)) :=
  ((List.finRange n).filter (· ∈ K)).map ({·})

/-- `0/1` value of a Boolean. -/
def bn (b : Bool) : ℕ := if b then 1 else 0

/-- The variable `(j, v)` of a block of `q` variables per vertex: index `v + n j` in `Fin (q n)`. -/
def xq {q n : ℕ} (j : Fin q) (v : Fin n) : Fin (q * n) := finProdFinEquiv (j, v)

/-- The hypotheses of lem:vertex-encoding (i)/(ii) on the data (the data part of
`Batch2.veFamily B C c`): `t ≥ 1`, arity `≤ B`, pairwise distinct `x_v`, costs `≤ S^C`, encoding
length `≤ S^c`. -/
def VEOk {t : ℕ} (B C c : ℕ) (A : VEData t) : Prop :=
  1 ≤ t ∧ A.Dk.D.Arity B ∧ Function.Injective A.xV ∧ (∀ v, A.κ v ≤ A.S ^ C) ∧ A.encLen ≤ A.S ^ c

/-- Binary length of a family of sets of vertices. -/
def famLen {n : ℕ} (𝓕 : List (Finset (Fin n))) : ℕ :=
  (𝓕.map fun F => F.card * (Nat.size n + 1) + 1).sum

/-- Binary length of a vertex-indexed family of sets of integers (`σ_v`, `ρ_v`). -/
def setsLen {n : ℕ} (σ : Fin n → Finset ℕ) : ℕ := ∑ v, ∑ a ∈ σ v, (Nat.size a + 1)

/-- The exponent `m / √log₂(2 + m)`. -/
noncomputable def mExp (m : ℕ) : ℝ := (m : ℝ) / Real.sqrt (Real.logb 2 (2 + (m : ℝ)))

/-! ## cor:connected-sets -/

/-- The three kinds of sets of cor:connected-sets: all sets, dominating sets, vertex covers. -/
inductive CSMode
  | plain
  | dom
  | cover
  deriving DecidableEq

namespace ConnSets

variable (X : VGraph)

/-- The condition of the mode. -/
def ModeCond : CSMode → Finset (Fin X.n) → Prop
  | .plain, _ => True
  | .dom, U => X.Dominating U
  | .cover, U => X.VertexCover U

/-- The clauses `x_u ∨ x_v` for the edges `uv` (vertex covers). -/
def coverClauses : List (Clause X.n) := (edgeList X.G).map fun e => ⟨e.1, true, e.2, true⟩

/-- The clauses of the mode. -/
def modeClauses (md : CSMode) : List (Clause X.n) := if md = .cover then coverClauses X else []

/-- The sets of the mode added to the family: the closed neighbourhoods (dominating sets). -/
def modeSets (md : CSMode) : List (Finset (Fin X.n)) :=
  if md = .dom then (List.finRange X.n).map X.closedNbhd else []

/-- **The instance of the proof of cor:connected-sets (i)**: variables `x_v`, no constraints, the
clauses of the mode, `V = V(G)`, `θ = 1`, the costs `κ_v`, the graph `G`, and the family `𝓕` with the
closed neighbourhoods for dominating sets. -/
def data (𝓕 : List (Finset (Fin X.n))) (md : CSMode) : VEData 1 :=
  ⟨⟨X.graphData [] (modeClauses X md), []⟩, X.n, fun v => v, true, 𝓕 ++ modeSets X md, X.κ⟩

open Classical in
/-- The number of sets `U` with `|U| = s`, `κ(U) = h`, `G[U]` connected, meeting every set of `𝓕`,
and of the mode. -/
noncomputable def count (𝓕 : List (Finset (Fin X.n))) (md : CSMode) (s h : ℤ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin X.n) =>
    (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧ X.Conn U ∧ (∀ F ∈ 𝓕, (U ∩ F).Nonempty) ∧
      ModeCond X md U).card

/-- The edge constraints of (ii): value `j₂` if both ends are selected, `j₃` if exactly one is, `1`
otherwise. -/
def edgeCons (j2 j3 : ℚ) : List (BoolConstraint X.n ℚ) :=
  (edgeList X.G).map fun e => bcOf {e.1, e.2} fun b =>
    if b e.1 && b e.2 then j2 else if b e.1 != b e.2 then j3 else 1

/-- **The instance of the proof of cor:connected-sets (ii)** for `j₂, j₃`: the edge constraints, the
clauses of the mode, `κ = 0`, the family `{{v} : v ∈ K}` with the closed neighbourhoods for
dominating sets. -/
def data2 (K : Finset (Fin X.n)) (md : CSMode) (j2 j3 : ℕ) : VEData 1 :=
  ⟨⟨X.graphData (edgeCons X j2 j3) (modeClauses X md), []⟩, X.n, fun v => v, true,
    singles K ++ modeSets X md, fun _ => 0⟩

open Classical in
/-- The number of sets `U` with `|U| = s`, `e(U) = i`, `∂(U) = j`, `G[U]` connected, `K ⊆ U`, and
of the mode. -/
noncomputable def count2 (K : Finset (Fin X.n)) (md : CSMode) (s : ℤ) (i j : ℕ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin X.n) =>
    (U.card : ℤ) = s ∧ X.eIn U = i ∧ X.bdry U = j ∧ X.Conn U ∧ K ⊆ U ∧ ModeCond X md U).card

end ConnSets

/-- **cor:connected-sets (i)**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "Take a variable `x_v` for every vertex `v`, and apply lem:vertex-encoding with
`V = V(G)`, `θ = 1`, the costs `κ_v` and the graph `G` … each number is `Φ_𝓘(s,h,1)` … For (i), the
instance has no constraints and the family is `𝓕`. For the dominating sets, add the closed
neighbourhoods `N_G[v]` … to the family. For the vertex covers, add the clause `x_u ∨ x_v` for every
edge `uv`. Then `L = 0`, `S ≤ 3n + |𝓕|` and the first bound of lem:vertex-encoding (i) applies."

Formal: for fixed `C ≥ 1` there is `c` such that for every graph with costs `≤ n^C`, family `𝓕` and
mode: the count is `Φ(s, h, 1)` of `ConnSets.data` for `s ≥ 1`; the instance has no `𝒞_k`, `L = 0`,
`S ≤ 3n + |𝓕|`, and (for `n ≥ 1`) satisfies the hypotheses of lem:vertex-encoding with `B = 1`.

Deviations: none beyond the common ones. -/
def CorConnectedSetsIR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ (X : VGraph) (𝓕 : List (Finset (Fin X.n))) (md : CSMode),
    CostsBounded X.κ X.n C →
    (∀ s h : ℤ, 1 ≤ s →
      (ConnSets.count X 𝓕 md s h : ℚ) = (ConnSets.data X 𝓕 md).Phi s h (fun _ => 1)) ∧
    (ConnSets.data X 𝓕 md).Dk.Ck = [] ∧ (ConnSets.data X 𝓕 md).Dk.D.I.totalWidth = 0 ∧
    (ConnSets.data X 𝓕 md).S ≤ 3 * X.n + 𝓕.length ∧
    (1 ≤ X.n → VEOk 1 C c (ConnSets.data X 𝓕 md))

/-- **cor:connected-sets (ii)**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "let `κ_v = 0`, let `j₂, j₃ ∈ [m+1]`, add for every edge `uv` a constraint on `x_u` and
`x_v` with value `j₂` if `x_u = x_v = 1`, value `j₃` if `x_u ≠ x_v`, and value `1` otherwise, and
impose the other conditions as above, with the family `{{v} : v ∈ K}`. These constraints multiply
the term of `U` by `j₂^{e(U)} j₃^{∂(U)}`, so `Φ_𝓘(s,0,1)` is a polynomial in `j₂` and `j₃` of degree at
most `m` in each, and interpolation gives the numbers. Here `L = 2m`, the family has at most `2n`
sets of total size at most `3n+2m`, and there are at most `m` clauses, so the second bound of (i) is
`2^{O(τ(n+m))}`. For the first bound, apply (iii) and lem:wide-exponents …: `X_∨` consists of the
variables `x_v`, …, `S ≤ 4n`, and the constraints outside the clauses have at most two variables each
and total width `2m`."

Formal: there is `c` such that for every graph, `K` and mode: the count is
`Σ_{j₂, j₃ ∈ [m+1]} ν_{i,j₂} ν_{j,j₃} Φ_{j₂,j₃}(s, 0, 1)` for `s ≥ 1`; for `j₂, j₃ ∈ [m+1]` the
instance has no `𝒞_k`, `S ≤ 4(n+m)`, `S' ≤ 6(n+m)`, satisfies the hypotheses of (i) with `B = 2`,
`C = 1` (for `n ≥ 1`), and read as data of (iii) (`ofVE`) its variables are exactly `X_∨`,
`S ≤ 4n`, `L = 2m`, `B_w ≤ 2`, and it is in the family of `LemVertexEncodingIIIT` (`C = 1`).

Deviations. (a) The counts with `K ⊆ U` and those of dominating sets or vertex covers are one
count with a set `K` and a mode (`K = ∅` gives the first number). -/
def CorConnectedSetsIIR : Prop :=
  ∃ c : ℕ, ∀ (X : VGraph) (K : Finset (Fin X.n)) (md : CSMode),
    (∀ (s : ℤ) (i j : ℕ), 1 ≤ s →
      (ConnSets.count2 X K md s i j : ℚ) =
        ∑ j2 ∈ Finset.Icc 1 (X.m + 1), ∑ j3 ∈ Finset.Icc 1 (X.m + 1),
          nu X.m i j2 * nu X.m j j3 * (ConnSets.data2 X K md j2 j3).Phi s 0 (fun _ => 1)) ∧
    ∀ j2 j3 : ℕ, 1 ≤ j2 → j2 ≤ X.m + 1 → 1 ≤ j3 → j3 ≤ X.m + 1 →
      (ConnSets.data2 X K md j2 j3).Dk.Ck = [] ∧
      (ConnSets.data2 X K md j2 j3).S ≤ 4 * (X.n + X.m) ∧
      (ConnSets.data2 X K md j2 j3).S' ≤ 6 * (X.n + X.m) ∧
      (1 ≤ X.n → VEOk 2 1 c (ConnSets.data2 X K md j2 j3)) ∧
      (ofVE (ConnSets.data2 X K md j2 j3)).XVeeExact ∧
      (ofVE (ConnSets.data2 X K md j2 j3)).S ≤ 4 * X.n ∧
      (ofVE (ConnSets.data2 X K md j2 j3)).L = 2 * X.m ∧
      (ofVE (ConnSets.data2 X K md j2 j3)).Bw ≤ 2 ∧
      (1 ≤ X.n → (ofVE (ConnSets.data2 X K md j2 j3)).Ok 1 c)

/-- The problem of cor:connected-sets (i): graph, family, mode, `(s, h)`. -/
noncomputable def connSetsProblem : Problem where
  Inp := Σ X : VGraph, List (Finset (Fin X.n)) × CSMode × ℤ × ℤ
  Out := ℕ
  spec x := ConnSets.count x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  size x := x.1.len + famLen x.2.1 + 2 + intBits x.2.2.2.1 + intBits x.2.2.2.2

/-- **cor:connected-sets (i)**. Tier **T** (stated, not to be proved in this model). **Depends on
`TandonHyp`** (taken as a hypothesis).

Paper: "Let `G` be a simple graph with `n` vertices, `m` edges and vertex costs, and let `𝓕` be a
family of sets of vertices of `G`. (i) For all integers `s ≥ 1` and `h`, each of the following numbers
can be computed in polynomial space and time `2^{O(τ̂(n+|𝓕|))}`: the number of sets `U ⊆ V(G)` with
`|U| = s` and `κ(U) = h` for which `G[U]` is connected and `U` meets every set of `𝓕`; and the numbers
of those sets `U` that are dominating sets, respectively vertex covers, of `G`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, the bound `2^{O(τ̂(n+|𝓕|))}` on the inputs with costs
`≤ n^C`, `1 ≤ s ≤ n` and `0 ≤ h ≤ n^{C+1}`.

Deviations: common ones (space; index range). -/
def CorConnectedSetsI (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    M.WithinExp connSetsProblem
      {x | CostsBounded x.1.κ x.1.n C ∧ 1 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ x.1.n ∧ 0 ≤ x.2.2.2.2 ∧
        x.2.2.2.2 ≤ (x.1.n : ℤ) ^ (C + 1)}
      (fun x => tauHat (x.1.n + x.2.1.length))

/-- The problem of cor:connected-sets (ii): graph, `K`, mode, `(s, i, j)`. -/
noncomputable def connSets2Problem : Problem where
  Inp := Σ X : VGraph, Finset (Fin X.n) × CSMode × ℤ × ℕ × ℕ
  Out := ℕ
  spec x := ConnSets.count2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  size x := x.1.len + x.1.n + 2 + intBits x.2.2.2.1 + Nat.size x.2.2.2.2.1 + Nat.size x.2.2.2.2.2

/-- **cor:connected-sets (ii)**. Tier **T** (stated, not to be proved in this model). **Depends on
`TandonHyp`** (second bound, through lem:vertex-encoding (i)) **and on `LemVertexEncodingIIIT`**
(first bound, through lem:vertex-encoding (iii), hence cor:components-width and thm:tandon-width);
both taken as hypotheses.

Paper: "(ii) For all integers `s ≥ 1`, `i` and `j`, each of the following numbers can be computed in
polynomial space, in time `2^{O(τ̂(n)+m/√log(2+m))}` and in time `2^{O(τ(n+m))}`: the number of sets
`U ⊆ V(G)` with `|U| = s`, `e(U) = i` and `∂(U) = j` for which `G[U]` is connected; for every
`K ⊆ V(G)`, the number of those sets `U` with `K ⊆ U`; and the numbers of those sets `U` that are
dominating sets, respectively vertex covers, of `G`."

Formal: `TandonHyp M → LemVertexEncodingIIIT M →` for fixed `C ≥ 1` (costs are part of the graph
but unused), both bounds on the inputs with `1 ≤ s ≤ n`, `i, j ≤ m`.

Deviations: (a) of `CorConnectedSetsIIR`; (b) the unused vertex costs of the input graph are bounded
by `n^C` (the paper's Preliminaries bound all costs so); common ones. -/
def CorConnectedSetsII (M : TimeModel) : Prop :=
  TandonHyp M → LemVertexEncodingIIIT M → ∀ C : ℕ, 1 ≤ C →
    let F : Set connSets2Problem.Inp := {x | CostsBounded x.1.κ x.1.n C ∧ 1 ≤ x.2.2.2.1 ∧
      x.2.2.2.1 ≤ x.1.n ∧ x.2.2.2.2.1 ≤ x.1.m ∧ x.2.2.2.2.2 ≤ x.1.m}
    M.WithinExp connSets2Problem F (fun x => tauHat x.1.n + mExp x.1.m) ∧
      M.WithinExp connSets2Problem F (fun x => tau (x.1.n + x.1.m))

/-! ## cor:sigma-rho -/

namespace SigmaRho

variable (X : VGraph) (k : ℕ)

/-- The neighbours of `v`, in increasing order (the paper's "fixed order"). -/
def nbrs (v : Fin X.n) : List (Fin X.n) := (List.finRange X.n).filter fun u => X.G.Adj v u

/-- The degree `d` of `v`. -/
def deg (v : Fin X.n) : ℕ := (nbrs X v).length

/-- `k_v = min{k, d}`. -/
def kv (v : Fin X.n) : ℕ := min k (deg X v)

/-- `β_v = ⌈log₂(k_v + 2)⌉`. -/
def beta (v : Fin X.n) : ℕ := Nat.clog 2 (kv X k v + 2)

/-- `t_v = ⌈d / β_v⌉` (`0` for `d = 0`). -/
def tv (v : Fin X.n) : ℕ := (deg X v + beta X k v - 1) / beta X k v

/-- The block `N_{v,ℓ+1}` (`ℓ` counted from `0`): at most `β_v` consecutive neighbours. -/
def block (v : Fin X.n) (l : ℕ) : List (Fin X.n) :=
  ((nbrs X v).drop (l * beta X k v)).take (beta X k v)

/-- Number of counters `Σ_v t_v`. -/
def na : ℕ := ∑ v, tv X k v

/-- The counter `z_{v,ℓ+1}`. -/
def zIdx (v : Fin X.n) (l : Fin (tv X k v)) : Fin (na X k) := finSigmaFinEquiv ⟨v, l⟩

/-- Domain size `k_v + 2` of a counter of `v` (domain `{0, …, k_v + 1}`). -/
def adom (y : Fin (na X k)) : ℕ := kv X k (finSigmaFinEquiv.symm y).1 + 2

/-- Shorthand for the wide constraints of the instance. -/
abbrev WC := WCons X.n (na X k) (adom X k)

/-- The edge constraints: `j₂` if both ends are selected, `1` otherwise. -/
def edgeW (j2 : ℚ) : List (WC X k) :=
  (edgeList X.G).map fun e => wcOf {e.1, e.2} ∅ fun B _ => if B e.1 && B e.2 then j2 else 1

/-- The block constraint of `v` and `ℓ+1`: `1[z_{v,ℓ+1} = min{k_v+1, z_{v,ℓ} + Σ_{u ∈ N_{v,ℓ+1}} x_u}]`,
with `z_{v,0} = 0`. -/
def blockW (v : Fin X.n) (l : Fin (tv X k v)) : WC X k :=
  wcOf (block X k v l).toFinset
    ({zIdx X k v l} ∪ (if (l : ℕ) = 0 then ∅ else {zIdx X k v ⟨l - 1, by have := l.isLt; omega⟩}))
    fun B A =>
      if A (zIdx X k v l) = min (kv X k v + 1)
          ((if (l : ℕ) = 0 then 0 else A (zIdx X k v ⟨l - 1, by have := l.isLt; omega⟩)) +
            ((block X k v l).map fun u => bn (B u)).sum)
      then 1 else 0

/-- The constraints of vertex `v`: for degree `0`, one constraint on `x_v` with value `1[0 ∈ σ_v]` at
`x_v = 1` and `1[0 ∈ ρ_v]` at `x_v = 0`; otherwise the block constraints and the last constraint on
`x_v` and `z_{v,t_v}`, with value `1[z ∈ σ_v]` at `x_v = 1` and `1[z ∈ ρ_v]` at `x_v = 0`. -/
def vertW (σ ρ : Fin X.n → Finset ℕ) (v : Fin X.n) : List (WC X k) :=
  if h : 0 < tv X k v then
    (List.finRange (tv X k v)).map (blockW X k v) ++
      [wcOf {v} {zIdx X k v ⟨tv X k v - 1, by omega⟩} fun B A =>
        if B v then (if A (zIdx X k v ⟨tv X k v - 1, by omega⟩) ∈ σ v then 1 else 0)
        else (if A (zIdx X k v ⟨tv X k v - 1, by omega⟩) ∈ ρ v then 1 else 0)]
  else
    [wcOf {v} ∅ fun B _ => if B v then (if 0 ∈ σ v then 1 else 0) else (if 0 ∈ ρ v then 1 else 0)]

/-- **The instance of the proof of cor:sigma-rho** for `j₂` (data of lem:vertex-encoding (iii)):
variables `x_v` (all in `X_∨`), the prefix-sum counters as auxiliary variables, the edge
constraints and the constraints of the vertices as wide constraints, no clauses, the graph `G`,
`V = V(G)`, `θ = 1`, `𝓕 = ∅`, the costs `κ_v`. -/
def data (σ ρ : Fin X.n → Finset ℕ) (j2 : ℕ) : WVEData 1 where
  nX := X.n
  na := na X k
  adom := adom X k
  wide := edgeW X k j2 ++ (List.finRange X.n).flatMap (vertW X k σ ρ)
  clauses := []
  nv _ := X.n
  G _ := X.G
  dec _ := X.dec
  var _ v := v
  nV := X.n
  xV v := v
  θ := true
  F := []
  κ := X.κ

/-- `d_U(v) = min{|N_G(v) ∩ U|, k+1}`. -/
def dU (U : Finset (Fin X.n)) (v : Fin X.n) : ℕ := min (X.nbhd v ∩ U).card (k + 1)

open Classical in
/-- The number of sets `U` with `|U| = s`, `e(U) = i`, `κ(U) = h`, `G[U]` connected,
`d_U(v) ∈ σ_v` for `v ∈ U` and `d_U(v) ∈ ρ_v` for `v ∉ U`. -/
noncomputable def count (σ ρ : Fin X.n → Finset ℕ) (s : ℤ) (i : ℕ) (h : ℤ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin X.n) =>
    (U.card : ℤ) = s ∧ X.eIn U = i ∧ (costOf X.κ U : ℤ) = h ∧ X.Conn U ∧
      (∀ v ∈ U, dU X k U v ∈ σ v) ∧ ∀ v ∉ U, dU X k U v ∈ ρ v).card

end SigmaRho

/-- **cor:sigma-rho**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof (technical-report version; journal table `tab:enc-connected`): `j₂ ∈ [m+1]`; edge
constraints `j₂` at `x_u = x_v = 1`; for a vertex of degree `0` a constraint on `x_v`; for degree
`d ≥ 1`, `k_v = min{k, d}`, `β_v = ⌈log(k_v+2)⌉`, blocks of at most `β_v` consecutive neighbours,
prefix-sum counters `z_{v,ℓ} ∈ {0, …, k_v+1}` with the block constraints and the last constraint. "At
an assignment with nonzero product, `z_{v,t_v} = d_U(v)` … So the product is `j₂^{e(U)}` if `U` meets
the conditions on `d_U`, and `0` otherwise; the variables `x_v` determine the counters. … the total
width is `L ≤ 5n+16m`, and the largest width is at most `3⌈log(n+1)⌉` … Apply (iii) with `V = V(G)`,
`θ = 1`, the costs `κ_v` and `𝓕 = ∅` …: there are no clauses, `X_∨` consists of the variables `x_v`,
the counters are determined, `S = 2n` and `S' = 2n+m ≤ S²`. The number sought is the coefficient of
`j₂^i` in `Φ_𝓘(s,h,1)`, of degree at most `m` in `j₂`, and interpolation gives it."

Formal: for fixed `C ≥ 1` there is `c` such that for every graph with costs `≤ n^C`, every `k` and
all `σ_v, ρ_v`: the count is `Σ_{j₂ ∈ [m+1]} ν_{i,j₂} Φ_{j₂}(s, h, 1)` for `s ≥ 1`; for `j₂ ∈ [m+1]`
the instance has `S = 2n`, `S' ≤ S²`, `L ≤ 5n + 16m`, `B_w ≤ 3⌈log₂(n+1)⌉`, and (for `n ≥ 1`) is in
the family of `LemVertexEncodingIIIT` (exactly `X_∨`, determined, table encoding `≤ (S+L+1)^c`).

Deviations. (a) The identity is stated for all `σ_v, ρ_v ⊆ ℕ` (values above `k+1` never occur). -/
def CorSigmaRhoR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ (X : VGraph) (k : ℕ) (σ ρ : Fin X.n → Finset ℕ),
    CostsBounded X.κ X.n C →
    (∀ (s : ℤ) (i : ℕ) (h : ℤ), 1 ≤ s →
      (SigmaRho.count X k σ ρ s i h : ℚ) =
        ∑ j2 ∈ Finset.Icc 1 (X.m + 1), nu X.m i j2 * (SigmaRho.data X k σ ρ j2).Phi s h (fun _ => 1)) ∧
    ∀ j2 : ℕ, 1 ≤ j2 → j2 ≤ X.m + 1 →
      (SigmaRho.data X k σ ρ j2).S = 2 * X.n ∧
      (SigmaRho.data X k σ ρ j2).S' ≤ (SigmaRho.data X k σ ρ j2).S ^ 2 ∧
      (SigmaRho.data X k σ ρ j2).L ≤ 5 * X.n + 16 * X.m ∧
      (SigmaRho.data X k σ ρ j2).Bw ≤ 3 * Nat.clog 2 (X.n + 1) ∧
      (1 ≤ X.n → (SigmaRho.data X k σ ρ j2).Ok C c)

/-- The problem of cor:sigma-rho: graph, `k`, `σ`, `ρ`, `(s, i, h)`. -/
noncomputable def sigmaRhoProblem : Problem where
  Inp := Σ X : VGraph, ℕ × (Fin X.n → Finset ℕ) × (Fin X.n → Finset ℕ) × ℤ × ℕ × ℤ
  Out := ℕ
  spec x := SigmaRho.count x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2
  size x := x.1.len + Nat.size x.2.1 + setsLen x.2.2.1 + setsLen x.2.2.2.1 + intBits x.2.2.2.2.1 +
    Nat.size x.2.2.2.2.2.1 + intBits x.2.2.2.2.2.2

/-- **cor:sigma-rho** (connected `(σ,ρ)`-sets). Tier **T** (stated, not to be proved in this
model). **Depends on `LemVertexEncodingIIIT`** (both bounds, through lem:vertex-encoding (iii), hence
cor:components-width and thm:tandon-width; taken as a hypothesis). Does not use `TandonHyp`.

Paper: "Let `G` be a simple graph with `n` vertices, `m` edges and vertex costs, let `k ≥ 0` be an
integer, and for every vertex `v` let `σ_v, ρ_v ⊆ {0, …, k+1}`. For `U ⊆ V(G)` and a vertex `v`, let
`d_U(v) = min{|N_G(v) ∩ U|, k+1}`. For all integers `s ≥ 1`, `i` and `h`, the number of sets
`U ⊆ V(G)` with `|U| = s`, `e(U) = i` and `κ(U) = h` such that `G[U]` is connected, `d_U(v) ∈ σ_v` for
every `v ∈ U` and `d_U(v) ∈ ρ_v` for every `v ∉ U` can be computed in polynomial space, in time
`2^{O(τ̂(n)+m/√log(2+m))}` and in time `2^{O(τ(n+m))}`."

Formal: `LemVertexEncodingIIIT M →` for fixed `C ≥ 1`, both bounds on the inputs with costs `≤ n^C`,
`k ≤ n`, `σ_v, ρ_v ⊆ {0, …, k+1}`, `1 ≤ s ≤ n`, `i ≤ m`, `0 ≤ h ≤ n^{C+1}`.

Deviations. (a) `k ≤ n` (an index-range restriction as in common deviation 4: for `k ≥ n` the
instance with `k = n` and `σ_v, ρ_v` cut to `{0, …, n+1}` has the same count, since
`|N_G(v) ∩ U| ≤ n - 1`; without it the sets `σ_v, ρ_v` could be longer than the time bound). -/
def CorSigmaRho (M : TimeModel) : Prop :=
  LemVertexEncodingIIIT M → ∀ C : ℕ, 1 ≤ C →
    let F : Set sigmaRhoProblem.Inp := {x | CostsBounded x.1.κ x.1.n C ∧ x.2.1 ≤ x.1.n ∧
      (∀ v, x.2.2.1 v ⊆ Finset.range (x.2.1 + 2) ∧ x.2.2.2.1 v ⊆ Finset.range (x.2.1 + 2)) ∧
      1 ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 ≤ x.1.n ∧ x.2.2.2.2.2.1 ≤ x.1.m ∧ 0 ≤ x.2.2.2.2.2.2 ∧
      x.2.2.2.2.2.2 ≤ (x.1.n : ℤ) ^ (C + 1)}
    M.WithinExp sigmaRhoProblem F (fun x => tauHat x.1.n + mExp x.1.m) ∧
      M.WithinExp sigmaRhoProblem F (fun x => tau (x.1.n + x.1.m))

/-! ## cor:class-counts -/

namespace ClassCounts

/-- A gate constraint: its variables (indices in `ℕ`) and its value as a function of an assignment
of all indices. -/
abbrev Gate := List ℕ × ((ℕ → Bool) → ℚ)

/-- A full adder on bits `a, b, c` with outputs `d` (weight `w`) and `d'` (weight `w+1`):
`1[a + b + c = d + 2d']`. -/
def fullAdder (a b c d d' : ℕ) : Gate :=
  ([a, b, c, d, d'], fun B =>
    if bn (B a) + bn (B b) + bn (B c) = bn (B d) + 2 * bn (B d') then 1 else 0)

/-- A half adder on bits `a, b`: `1[a + b = d + 2d']`. -/
def halfAdder (a b d d' : ℕ) : Gate :=
  ([a, b, d, d'], fun B => if bn (B a) + bn (B b) = bn (B d) + 2 * bn (B d') then 1 else 0)

/-- **The adders at one weight** `w`: while at least two bits of weight `w` remain, replace three of
them (the first three) by a full adder, or the last two by a half adder; the new bit `d` of weight
`w` joins the bits of weight `w`, and `d'` the bits of weight `w+1`. Fresh gate variables are
`f, f+1, …`. Returns the adders, the remaining bit of weight `w` (if any), the bits of weight `w+1`,
and the next fresh index. -/
def adderLevel : List ℕ → ℕ → List Gate × List ℕ × List ℕ × ℕ
  | [], f => ([], [], [], f)
  | [a], f => ([], [a], [], f)
  | [a, b], f => ([halfAdder a b f (f + 1)], [f], [f + 1], f + 2)
  | a :: b :: c :: rest, f =>
    let r := adderLevel (rest ++ [f]) (f + 2)
    (fullAdder a b c f (f + 1) :: r.1, r.2.1, (f + 1) :: r.2.2.1, r.2.2.2)
termination_by L => L.length

/-- **The adder tree**: the adders at weights `w = 0, 1, 2, …` in turn (`fuel` bounds the number of
weights). Returns the adders, the bits `b_0, b_1, …` (one per weight), and the next fresh index. -/
def adderTree : ℕ → List ℕ → ℕ → List Gate × List ℕ × ℕ
  | 0, _, f => ([], [], f)
  | fuel + 1, L, f =>
    if L.isEmpty then ([], [], f) else
      let r := adderLevel L f
      let rest := adderTree fuel r.2.2.1 r.2.2.2
      (r.1 ++ rest.1, r.2.1 ++ rest.2.1, rest.2.2)

/-- **The multiplexers** for the bits `bs = b_0, …, b_{β-1}` and the leaf function `g`: gate
variables `o_{ℓ,p}` (`ℓ ∈ [β]`, `p < 2^{β-ℓ}`, index `base + 2^β - 2^{β-ℓ+1} + p`); for `ℓ = 1` the
constraint `1[o_{1,p} = g(2p + b_0)]`, for `ℓ ≥ 2` the constraint
`1[o_{ℓ,p} = o_{ℓ-1, 2p + b_{ℓ-1}}]`, and the final constraint `1[o_{β,0} = 1]`. Returns the
constraints and the next fresh index. -/
def muxGates (g : ℕ → Bool) (bs : List ℕ) (base : ℕ) : List Gate × ℕ :=
  let β := bs.length
  let o : ℕ → ℕ → ℕ := fun l p => base + (2 ^ β - 2 ^ (β - l + 1)) + p
  let bit : ℕ → ℕ := fun w => bs.getD w 0
  let leaves : List Gate := (List.range (2 ^ (β - 1))).map fun p =>
    ([bit 0, o 1 p], fun B => if B (o 1 p) = g (2 * p + bn (B (bit 0))) then 1 else 0)
  let inner : List Gate := (List.range' 2 (β - 1)).flatMap fun l =>
    (List.range (2 ^ (β - l))).map fun p =>
      ([bit (l - 1), o (l - 1) (2 * p), o (l - 1) (2 * p + 1), o l p], fun B =>
        if B (o l p) = (if B (bit (l - 1)) then B (o (l - 1) (2 * p + 1)) else B (o (l - 1) (2 * p)))
        then 1 else 0)
  let root : Gate := ([o β 0], fun B => if B (o β 0) then 1 else 0)
  (leaves ++ inner ++ [root], base + 2 ^ β - 1)

/-- The gates of one nonempty class with vertex variables `bits`: the adder tree, then the
multiplexers for `g_i(c) = 1[min{c, k+1} ∈ 𝒜_i]`. -/
def classGates (k : ℕ) (A : Finset ℕ) (bits : List ℕ) (fresh : ℕ) : List Gate × ℕ :=
  let ad := adderTree (bits.length + 1) bits fresh
  let mx := muxGates (fun c => decide (min c (k + 1) ∈ A)) ad.2.1 ad.2.2
  (ad.1 ++ mx.1, mx.2)

variable (X : VGraph) (nc : ℕ) (cls : Fin X.n → Fin nc) (k : ℕ) (𝒜 : Fin nc → Finset ℕ)

/-- The vertices of class `i` (as indices). -/
def members (i : Fin nc) : List ℕ := ((List.finRange X.n).filter fun v => cls v = i).map Fin.val

/-- The gates of all nonempty classes, class after class, gate variables from index `n` on. -/
def allGates : List Gate × ℕ :=
  (List.finRange nc).foldl (fun acc i =>
    if members X nc cls i = [] then acc else
      let r := classGates k (𝒜 i) (members X nc cls i) acc.2
      (acc.1 ++ r.1, r.2)) ([], X.n)

/-- The product of `1[0 ∈ 𝒜_i]` over the empty classes. -/
def emptyFactor : ℚ :=
  (((List.finRange nc).filter fun i => members X nc cls i = []).map fun i =>
    if 0 ∈ 𝒜 i then (1 : ℚ) else 0).prod

/-- Number of variables: `x_v` (indices `< n`) and the gate variables. -/
def nX : ℕ := max X.n (allGates X nc cls k 𝒜).2

/-- A gate as a Boolean constraint on `Fin nX`. -/
def gateCons {N : ℕ} (gt : Gate) : BoolConstraint N ℚ :=
  bcOf (Finset.univ.filter fun x : Fin N => (x : ℕ) ∈ gt.1)
    fun B => gt.2 fun j => if h : j < N then B ⟨j, h⟩ else false

/-- **The instance of the proof of cor:class-counts**: Boolean variables `x_v` and the gate
variables, the adder and multiplexer constraints of every nonempty class, one constraint with empty
scope and value `Π_{V_i = ∅} 1[0 ∈ 𝒜_i]`, no clauses, the graph `G`, `V = V(G)`, `θ = 1`, `𝓕 = ∅`,
the costs `κ_v`. -/
def data : VEData 1 :=
  ⟨⟨{ I := ⟨nX X nc cls k 𝒜, (allGates X nc cls k 𝒜).1.map gateCons ++
          [bcOf ∅ fun _ => emptyFactor X nc cls 𝒜]⟩
      clauses := []
      nv := fun _ => X.n
      G := fun _ => X.G
      dec := fun _ => X.dec
      var := fun _ v => Fin.castLE (le_max_left _ _) v }, []⟩,
    X.n, fun v => Fin.castLE (le_max_left _ _) v, true, [], X.κ⟩

open Classical in
/-- The number of sets `U` with `|U| = s`, `κ(U) = h`, `G[U]` connected and
`min{|U ∩ V_i|, k+1} ∈ 𝒜_i` for every class. -/
noncomputable def count (s h : ℤ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin X.n) =>
    (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧ X.Conn U ∧
      ∀ i, min (U.filter fun v => cls v = i).card (k + 1) ∈ 𝒜 i).card

end ClassCounts

/-- **cor:class-counts**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof (technical-report version; journal table `tab:enc-connected`): adders reduce the bits
`x_v`, `v ∈ V_i`, to the binary digits of `|U ∩ V_i|`; multiplexers evaluate
`g_i(c) = 1[min{c,k+1} ∈ 𝒜_i]`; "the number of the statement is `Φ_𝓘(s,h,1)` … with `V = V(G)`,
`θ = 1`, the costs `κ_v`, the graph `G` and `𝓕 = ∅`. … So `𝓘` has at most `5n` variables, all Boolean,
no clauses, constraints on at most five variables each and total width at most `13n`, and its values
have binary encodings of length `n^{O(1)}`. (i) with `B = 5` and `S ≤ 19n` gives the bounds."

Formal: for fixed `C ≥ 1` there is `c` such that for every graph with costs `≤ n^C`, class map, `k`
and `𝒜`: the count is `Φ(s, h, 1)` for `s ≥ 1`; the instance has no `𝒞_k`, no clauses, at most `5n`
variables, total width `≤ 13n`, `S ≤ 19n`, and (for `n ≥ 1`) satisfies the hypotheses of (i) with
`B = 5`.

Deviations. (a) The partition into classes is a map `cls : Fin n → Fin nc` (classes may be empty).
(b) The paper drops empty classes with `0 ∈ 𝒜_i` and outputs `0` if an empty class has
`0 ∉ 𝒜_i`; here one constraint with empty scope (width `0`) carries the factor
`Π_{V_i = ∅} 1[0 ∈ 𝒜_i]`. (c) The adder at weight `w` takes the first three bits of the current list
(the paper: "three of them"). -/
def CorClassCountsR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ (X : VGraph) (nc : ℕ) (cls : Fin X.n → Fin nc) (k : ℕ)
    (𝒜 : Fin nc → Finset ℕ), CostsBounded X.κ X.n C →
    (∀ s h : ℤ, 1 ≤ s →
      (ClassCounts.count X nc cls k 𝒜 s h : ℚ) =
        (ClassCounts.data X nc cls k 𝒜).Phi s h (fun _ => 1)) ∧
    (ClassCounts.data X nc cls k 𝒜).Dk.Ck = [] ∧
    (ClassCounts.data X nc cls k 𝒜).Dk.D.clauses = [] ∧
    (ClassCounts.data X nc cls k 𝒜).Dk.D.I.nX ≤ 5 * X.n ∧
    (ClassCounts.data X nc cls k 𝒜).Dk.D.I.totalWidth ≤ 13 * X.n ∧
    (ClassCounts.data X nc cls k 𝒜).S ≤ 19 * X.n ∧
    (1 ≤ X.n → VEOk 5 C c (ClassCounts.data X nc cls k 𝒜))

/-- The problem of cor:class-counts: graph, class map, `k`, `𝒜`, `(s, h)`. -/
noncomputable def classCountsProblem : Problem where
  Inp := Σ X : VGraph, Σ nc : ℕ, (Fin X.n → Fin nc) × ℕ × (Fin nc → Finset ℕ) × ℤ × ℤ
  Out := ℕ
  spec x := ClassCounts.count x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2
  size x := x.1.len + x.2.1 + x.1.n * (Nat.size x.2.1 + 1) + Nat.size x.2.2.2.1 +
    setsLen x.2.2.2.2.1 + intBits x.2.2.2.2.2.1 + intBits x.2.2.2.2.2.2

/-- **cor:class-counts** (connected sets with class counts). Tier **T** (stated, not to be proved in
this model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `G` be a simple graph with `n` vertices, `m` edges and vertex costs whose vertex set is
partitioned into classes `V_1, …, V_t`, let `k ≥ 0` be an integer, and for every `i ∈ [t]` let
`𝒜_i ⊆ {0, …, k+1}`. For all integers `s ≥ 1` and `h`, the number of sets `U ⊆ V(G)` with `|U| = s`
and `κ(U) = h` such that `G[U]` is connected and `min{|U ∩ V_i|, k+1} ∈ 𝒜_i` for every `i ∈ [t]` can
be computed in polynomial space, in time `2^{O(τ̂(n))}` and in time `2^{O(τ(n+m))}`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, both bounds on the inputs with costs `≤ n^C`, at most `n`
classes, `k ≤ n`, `𝒜_i ⊆ {0, …, k+1}`, `1 ≤ s ≤ n`, `0 ≤ h ≤ n^{C+1}`.

Deviations. (a) `k ≤ n`, as in `CorSigmaRho` (a) (`|U ∩ V_i| ≤ n`). (b) At most `n` classes (true for
a partition into nonempty classes; the proof also allows empty classes, which the family keeps,
but without a bound on their number the input could be longer than the time bound). -/
def CorClassCounts (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    let F : Set classCountsProblem.Inp := {x | CostsBounded x.1.κ x.1.n C ∧
      x.2.1 ≤ x.1.n ∧ x.2.2.2.1 ≤ x.1.n ∧
      (∀ i, x.2.2.2.2.1 i ⊆ Finset.range (x.2.2.2.1 + 2)) ∧ 1 ≤ x.2.2.2.2.2.1 ∧
      x.2.2.2.2.2.1 ≤ x.1.n ∧ 0 ≤ x.2.2.2.2.2.2 ∧ x.2.2.2.2.2.2 ≤ (x.1.n : ℤ) ^ (C + 1)}
    M.WithinExp classCountsProblem F (fun x => tauHat x.1.n) ∧
      M.WithinExp classCountsProblem F (fun x => tau (x.1.n + x.1.m))

/-! ## cor:connected-partitions -/

namespace ConnPart

variable (X : VGraph) (r : ℕ)

/-- The variable `x_{v,i}`. -/
def xi (v : Fin X.n) (i : Fin r) : Fin (X.n * r) := finProdFinEquiv (v, i)

/-- `G'`: `r` disjoint copies of `G`; the copy of `v` in copy `i` is the vertex `x_{v,i}`. -/
def copies : SimpleGraph (Fin (X.n * r)) :=
  SimpleGraph.fromRel fun a b => (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 ∧
    X.G.Adj (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1

/-- The constraint of vertex `v`: `1` if exactly one of `x_{v,1}, …, x_{v,r}` is `1`. -/
def vertCons (v : Fin X.n) : BoolConstraint (X.n * r) ℚ :=
  bcOf (Finset.univ.image (xi X r v)) fun B =>
    if ((List.finRange r).filter fun i => B (xi X r v i)).length = 1 then 1 else 0

/-- The constraints of the crossing edges: for every edge `uv`, value `1` if `x_{u,i} = x_{v,i} = 1`
for some `i`, and `j₀` otherwise. -/
def edgeCons (j0 : ℚ) : List (BoolConstraint (X.n * r) ℚ) :=
  (edgeList X.G).map fun e => bcOf (Finset.univ.image (xi X r e.1) ∪ Finset.univ.image (xi X r e.2))
    fun B => if (List.finRange r).any (fun i => B (xi X r e.1 i) && B (xi X r e.2 i)) then 1 else j0

/-- The instance with the given constraints: variables `x_{v,i}`, the graph `G'`,
`V = V(G) × [r]` (the vertices of `G'`) with `x_{(v,i)} = x_{v,i}`, `θ = 1`, `𝓕 = ∅`, and the cost
`(n+1)^{i-1}` of `(v,i)` (`i` counted from `1`). -/
noncomputable def data (cons : List (BoolConstraint (X.n * r) ℚ)) : VEData 1 :=
  ⟨⟨{ I := ⟨X.n * r, cons⟩
      clauses := []
      nv := fun _ => X.n * r
      G := fun _ => copies X r
      dec := fun _ => Classical.decRel _
      var := fun _ a => a }, []⟩,
    X.n * r, fun a => a, true, [], fun a => (X.n + 1) ^ ((finProdFinEquiv.symm a).2 : ℕ)⟩

/-- **The instance of the proof for the first number**: the vertex constraints. -/
noncomputable def data1 : VEData 1 := data X r ((List.finRange X.n).map (vertCons X r))

/-- **The instance of the proof for the second number**, for `j₀`: the vertex constraints and the
constraints of the crossing edges. -/
noncomputable def data2 (j0 : ℕ) : VEData 1 := data X r ((List.finRange X.n).map (vertCons X r) ++ edgeCons X r j0)

/-- `h = Σ_i (n+1)^{i-1} s_i`. -/
def code (s : Fin r → ℤ) : ℤ := ∑ i : Fin r, ((X.n : ℤ) + 1) ^ (i : ℕ) * s i

/-- The part `V_i = π⁻¹(i)` of a map `π : V(G) → [r]`. -/
def part (π : Fin X.n → Fin r) (i : Fin r) : Finset (Fin X.n) := Finset.univ.filter fun v => π v = i

/-- The number of edges whose ends lie in different parts. -/
def cut (π : Fin X.n → Fin r) : ℕ := (edgeList X.G).countP fun e => decide (π e.1 ≠ π e.2)

open Classical in
/-- The number of tuples `(V_1, …, V_r)` of pairwise disjoint sets with union `V(G)` (maps
`π : V(G) → [r]`) with `|V_i| = s_i` and `G[V_i]` connected for every `i`. -/
noncomputable def count1 (s : Fin r → ℤ) : ℕ :=
  (Finset.univ.filter fun π : Fin X.n → Fin r =>
    ∀ i, ((part X r π i).card : ℤ) = s i ∧ X.Conn (part X r π i)).card

open Classical in
/-- The number of those tuples with exactly `j` crossing edges. -/
noncomputable def count2 (s : Fin r → ℤ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Fin X.n → Fin r =>
    (∀ i, ((part X r π i).card : ℤ) = s i ∧ X.Conn (part X r π i)) ∧ cut X r π = j).card

end ConnPart

/-- **cor:connected-partitions**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof (technical-report version; journal table `tab:enc-connected`): variables `x_{v,i}`,
the vertex constraints `1[exactly one x_{v,i} = 1]`, `G'` the `r` disjoint copies, `V = V(G) × [r]`
with costs `(n+1)^{i-1}`; "`κ(U_φ)` determines `|V_1|, …, |V_r|` … and the first number is
`Φ_𝓘(n,h,r)` for `h = Σ_i (n+1)^{i-1} s_i`. The instance has `rn` variables and total width `rn`, and
`G'` has `rn` vertices, so `S = 3rn` … For the second number, let `j₀ ∈ [m+1]`, add for every edge
`uv` of `G` a constraint … with value `1` if `x_{u,i} = x_{v,i} = 1` for some `i` and value `j₀`
otherwise, and interpolate in `j₀`. The total width is `rn + 2rm`, so `S = O(n+m)` … the constraints
have at most `2r` variables each and all variables are variables of vertices of `G'`, so (iii) with
`S = 2rn` and lem:wide-exponents … give the first bound."

Formal: for fixed `r ≥ 2` there is `c` such that for every graph: for `1 ≤ s_i ≤ n`, the first number is
`Φ(n, Σ_i (n+1)^{i-1} s_i, r)` of `data1` and the second is
`Σ_{j₀ ∈ [m+1]} ν_{j,j₀} Φ_{j₀}(n, Σ_i (n+1)^{i-1} s_i, r)` of `data2 j₀`; `data1` has `S = 3rn` and
satisfies the hypotheses of (i) with `B = r`, `C = r` (for `n ≥ 1`); for `j₀ ∈ [m+1]`, `data2 j₀` has
`S ≤ 3r(n+m)`, `S' ≤ 4r(n+m)`, satisfies the hypotheses of (i) with `B = 2r`, `C = r`, and read as
data of (iii) it has `S = 2rn`, `L = rn + 2rm`, `B_w ≤ 2r` and is in the family of
`LemVertexEncodingIIIT` (`C = r`).

Deviations. (a) Tuples `(V_1, …, V_r)` of pairwise disjoint sets with union `V(G)` are maps
`π : V(G) → [r]` (`V_i = π⁻¹(i)`). (b) The vertex costs of the input graph are not used.
(c) The identities are stated for `1 ≤ s_i ≤ n` (for `s_i > n` the count is `0`, but
`Σ_i (n+1)^{i-1} s_i` can then equal the code of another size vector, so the paper's identity needs
`s_i ≤ n`, which its proof uses: "as these lie in `{0, …, n}`"). -/
def CorConnectedPartitionsR : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ c : ℕ, ∀ X : VGraph,
    (∀ s : Fin r → ℤ, (∀ i, 1 ≤ s i ∧ s i ≤ X.n) →
      (ConnPart.count1 X r s : ℚ) = (ConnPart.data1 X r).Phi X.n (ConnPart.code X r s) (fun _ => r)) ∧
    (∀ (s : Fin r → ℤ) (j : ℕ), (∀ i, 1 ≤ s i ∧ s i ≤ X.n) →
      (ConnPart.count2 X r s j : ℚ) =
        ∑ j0 ∈ Finset.Icc 1 (X.m + 1),
          nu X.m j j0 * (ConnPart.data2 X r j0).Phi X.n (ConnPart.code X r s) (fun _ => r)) ∧
    (ConnPart.data1 X r).S = 3 * r * X.n ∧ (1 ≤ X.n → VEOk r r c (ConnPart.data1 X r)) ∧
    ∀ j0 : ℕ, 1 ≤ j0 → j0 ≤ X.m + 1 →
      (ConnPart.data2 X r j0).S ≤ 3 * r * (X.n + X.m) ∧
      (ConnPart.data2 X r j0).S' ≤ 4 * r * (X.n + X.m) ∧
      (1 ≤ X.n → VEOk (2 * r) r c (ConnPart.data2 X r j0)) ∧
      (ofVE (ConnPart.data2 X r j0)).S = 2 * r * X.n ∧
      (ofVE (ConnPart.data2 X r j0)).L = r * X.n + 2 * r * X.m ∧
      (ofVE (ConnPart.data2 X r j0)).Bw ≤ 2 * r ∧
      (1 ≤ X.n → (ofVE (ConnPart.data2 X r j0)).Ok r c)

/-- The problem of the first number of cor:connected-partitions (fixed `r`): graph, `(s_i)`. -/
noncomputable def connPart1Problem (r : ℕ) : Problem where
  Inp := VGraph × (Fin r → ℤ)
  Out := ℕ
  spec x := ConnPart.count1 x.1 r x.2
  size x := x.1.len + ∑ i, intBits (x.2 i)

/-- The problem of the second number (fixed `r`): graph, `(s_i)`, `j`. -/
noncomputable def connPart2Problem (r : ℕ) : Problem where
  Inp := VGraph × (Fin r → ℤ) × ℕ
  Out := ℕ
  spec x := ConnPart.count2 x.1 r x.2.1 x.2.2
  size x := x.1.len + ∑ i, intBits (x.2.1 i) + Nat.size x.2.2

/-- **cor:connected-partitions**. Tier **T** (stated, not to be proved in this model). **Depends on
`TandonHyp`** (first number; second number, second bound) **and on `LemVertexEncodingIIIT`** (second
number, first bound, through lem:vertex-encoding (iii)); both taken as hypotheses.

Paper: "Let `r ≥ 2` be fixed and let `G` be a simple graph with `n` vertices and `m` edges. For all
integers `s_1, …, s_r ≥ 1`, the number of tuples `(V_1, …, V_r)` of pairwise disjoint sets with union
`V(G)` such that `|V_i| = s_i` and `G[V_i]` is connected for every `i ∈ [r]` can be computed in
polynomial space and time `2^{O(τ̂(n))}`. For every integer `j`, the number of these tuples for which
exactly `j` edges of `G` have their ends in two different sets can be computed in polynomial space,
in time `2^{O(τ̂(n)+m/√log(2+m))}` and in time `2^{O(τ(n+m))}`."

Formal: `TandonHyp M → LemVertexEncodingIIIT M →` for fixed `r ≥ 2`, the three bounds on the inputs
with costs `0` (the graph has no costs), `1 ≤ s_i ≤ n` and `j ≤ m`.

Deviations: (a) and (c) of `CorConnectedPartitionsR` (the family's `s_i ≤ n` is also common
deviation 4); common ones. -/
def CorConnectedPartitions (M : TimeModel) : Prop :=
  TandonHyp M → LemVertexEncodingIIIT M → ∀ r : ℕ, 2 ≤ r →
    M.WithinExp (connPart1Problem r)
        {x | (∀ v, x.1.κ v = 0) ∧ ∀ i, 1 ≤ x.2 i ∧ x.2 i ≤ x.1.n} (fun x => tauHat x.1.n) ∧
      M.WithinExp (connPart2Problem r)
        {x | (∀ v, x.1.κ v = 0) ∧ (∀ i, 1 ≤ x.2.1 i ∧ x.2.1 i ≤ x.1.n) ∧ x.2.2 ≤ x.1.m}
        (fun x => tauHat x.1.n + mExp x.1.m) ∧
      M.WithinExp (connPart2Problem r)
        {x | (∀ v, x.1.κ v = 0) ∧ (∀ i, 1 ≤ x.2.1 i ∧ x.2.1 i ≤ x.1.n) ∧ x.2.2 ≤ x.1.m}
        (fun x => tau (x.1.n + x.1.m))

/-! ## thm:steiner-forest -/

namespace Steiner

variable (X : VGraph)

/-- The graph whose edges are the pairs of `P` with distinct vertices. -/
def pairGraph (P : List (Fin X.n × Fin X.n)) : SimpleGraph (Fin X.n) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈ P

/-- The set `T` of vertices that lie in a pair of `D`. -/
def terminals (D : List (Fin X.n × Fin X.n)) : Finset (Fin X.n) :=
  Finset.univ.filter fun v => ∃ p ∈ D, p.1 = v ∨ p.2 = v

/-- `U` connects `D`: for every pair `{u, u'}` of `D`, `u, u' ∈ U` and they lie in one component of
`G[U]` (a pair `{u, u}` only requires `u ∈ U`). -/
def Connects (D : List (Fin X.n × Fin X.n)) (U : Finset (Fin X.n)) : Prop :=
  ∀ p ∈ D, ∃ (h1 : p.1 ∈ U) (h2 : p.2 ∈ U),
    (X.G.induce (U : Set (Fin X.n))).Reachable ⟨p.1, h1⟩ ⟨p.2, h2⟩

/-- One step of the spanning forest: keep the pair if its ends carry different labels, and merge the
labels. -/
def forestStep (st : (Fin X.n → Fin X.n) × List (Fin X.n × Fin X.n)) (p : Fin X.n × Fin X.n) :
    (Fin X.n → Fin X.n) × List (Fin X.n × Fin X.n) :=
  if st.1 p.1 = st.1 p.2 then st
  else (fun w => if st.1 w = st.1 p.2 then st.1 p.1 else st.1 w, st.2 ++ [p])

/-- **The spanning forest `D'`** of the second bound: the pairs of `D` with distinct vertices kept
greedily, in the order of `D`, when they join two components of the pairs kept so far. -/
def forestOf (D : List (Fin X.n × Fin X.n)) : List (Fin X.n × Fin X.n) :=
  (D.foldl (forestStep X) (id, [])).2

/-- **The instance of the proof of thm:steiner-forest**, with the pairs `P` in the second graph:
variables `x_v`, no constraints, no clauses, `V = V(G)`, `θ = 1`, the costs `κ_v`,
`𝓕 = {{v} : v ∈ T}` for the terminals `T` of `D`, `t = 2`, `G_1 = G`, `G_2 = G` plus the pairs of `P`
as edges, `x_v` the variable of `v` in both graphs. `P = D` gives `G_D` (first bound), `P = D'`
(`forestOf`) the instance of the second bound. -/
noncomputable def data (D P : List (Fin X.n × Fin X.n)) : VEData 2 :=
  ⟨⟨{ I := ⟨X.n, []⟩
      clauses := []
      nv := fun _ => X.n
      G := fun i => if i = 0 then X.G else X.G ⊔ pairGraph X P
      dec := fun _ => Classical.decRel _
      var := fun _ v => v }, []⟩,
    X.n, fun v => v, true, singles (terminals X D), X.κ⟩

open Classical in
/-- The number of sets `U` with `κ(U) = h` that connect `D`. -/
noncomputable def count (D : List (Fin X.n × Fin X.n)) (h : ℤ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin X.n) => (costOf X.κ U : ℤ) = h ∧ Connects X D U).card

end Steiner

/-- **thm:steiner-forest**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof (technical-report version; journal table `tab:enc-connected`): "apply
lem:vertex-encoding with no constraints, `V = V(G)`, `θ = 1`, the costs `κ_v`, `𝓕 = {{v} : v ∈ T}`,
`t = 2`, `G_1 = G` and `G_2 = G_D` … For `U ⊇ T`, … `k(G_D[U]) ≤ k(G[U])`, with equality exactly if `U`
connects `D`. So the number is the sum of `Φ_𝓘(s,h,a,a)` over `s` and `a ≥ 0`. Here `L = 0`,
`|𝓕| ≤ n` and `G_1, G_2` have `n` vertices each, so `S ≤ 4n` … For the second bound, let `D'` be the
edge set of a spanning forest of the graph … whose edges are the pairs of `D` with distinct vertices
… With `D'` in place of `D` in the definition of `G_2`, but `T` unchanged, the argument above holds as
written, `𝒞_∨ = ∅`, the sets of `𝓕` have at most `n` elements together, and `G_1` and `G_2` have
together at most `2m+n-1` edges, so the second bound … is `2^{O(τ(4n+n+2m+n))}`."

Formal: for fixed `C ≥ 1` there is `c` such that for every graph with costs `≤ n^C` and list `D` of
pairs: for `P ∈ {D, D'}` the count is `Σ_{s, a ∈ {0, …, n}} Φ_P(s, h, (a, a))`; both instances have
`S ≤ 4n`; the instance with `D'` has `m ≤ 2m(G) + n` and `S' ≤ 6n + 2m`; both satisfy the hypotheses
of (i) with `B = 1` (for `n ≥ 1`).

Deviations. (a) `G_D` is `G ⊔ (pairs as edges)` (the paper adds an edge for every pair of distinct,
non-adjacent vertices: the same graph). (b) `D` is a list; the spanning forest is the greedy one in
the order of the list. -/
def ThmSteinerForestR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ (X : VGraph) (D : List (Fin X.n × Fin X.n)),
    CostsBounded X.κ X.n C →
    (∀ P ∈ [D, Steiner.forestOf X D], ∀ h : ℤ,
      (Steiner.count X D h : ℚ) =
        ∑ s ∈ Finset.range (X.n + 1), ∑ a ∈ Finset.range (X.n + 1),
          (Steiner.data X D P).Phi s h ![(a : ℤ), a]) ∧
    (Steiner.data X D D).S ≤ 4 * X.n ∧ (Steiner.data X D (Steiner.forestOf X D)).S ≤ 4 * X.n ∧
    (Steiner.data X D (Steiner.forestOf X D)).Dk.D.m ≤ 2 * X.m + X.n ∧
    (Steiner.data X D (Steiner.forestOf X D)).S' ≤ 6 * X.n + 2 * X.m ∧
    (1 ≤ X.n → VEOk 1 C c (Steiner.data X D D) ∧
      VEOk 1 C c (Steiner.data X D (Steiner.forestOf X D)))

/-- The problem of thm:steiner-forest: graph, pairs, `h`. -/
noncomputable def steinerProblem : Problem where
  Inp := Σ X : VGraph, List (Fin X.n × Fin X.n) × ℤ
  Out := ℕ
  spec x := Steiner.count x.1 x.2.1 x.2.2
  size x := x.1.len + x.2.1.length * (2 * Nat.size x.1.n + 2) + intBits x.2.2

/-- **thm:steiner-forest**. Tier **T** (stated, not to be proved in this model). **Depends on
`TandonHyp`** (taken as a hypothesis).

Paper: "Let `G` be a simple graph with `n` vertices, `m` edges and vertex costs, and let `D` be a set
of pairs of vertices. For every integer `h`, the number of sets `U ⊆ V(G)` with `κ(U) = h` that
connect `D` can be computed in polynomial space, in time `2^{O(τ̂(n))}` and in time
`2^{O(τ(n+m))}`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, both bounds on the inputs with costs `≤ n^C`, `D` without
repetitions (a set of ordered pairs) and `0 ≤ h ≤ n^{C+1}`.

Deviations. (a) Pairs are ordered pairs in a list without repetition (an unordered pair may occur in
both orders; this at most doubles the list). -/
def ThmSteinerForest (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    let F : Set steinerProblem.Inp := {x | CostsBounded x.1.κ x.1.n C ∧ x.2.1.Nodup ∧
      0 ≤ x.2.2 ∧ x.2.2 ≤ (x.1.n : ℤ) ^ (C + 1)}
    M.WithinExp steinerProblem F (fun x => tauHat x.1.n) ∧
      M.WithinExp steinerProblem F (fun x => tau (x.1.n + x.1.m))

/-! ## cor:steiner-forest-edges -/

namespace SteinerEdges

variable {n : ℕ} (G : Multigraph n) (κ : Fin G.m → ℕ)

/-- **The subdivision `G'` of the proof**: vertices `V(G) ∪ E(G)` (`v < n` a vertex, `n + e` the
edge `e`), every edge adjacent to its ends; cost `0` at the vertices of `G` and `κ_e` at `e`. -/
noncomputable def subdiv : VGraph :=
  ⟨n + G.m,
    SimpleGraph.fromRel fun a b => ∃ e : Fin G.m, (b : ℕ) = n + e ∧
      (((G.edges.get e).1 : ℕ) = a ∨ ((G.edges.get e).2 : ℕ) = a),
    Classical.decRel _,
    fun a => if h : (a : ℕ) < n then 0 else κ ⟨a - n, by have := a.isLt; omega⟩⟩

/-- The pairs of the proof: those of `D` and `{v, v}` for every vertex `v` of `G`. -/
def pairs (D : List (Fin n × Fin n)) : List (Fin (n + G.m) × Fin (n + G.m)) :=
  D.map (fun p => (Fin.castAdd G.m p.1, Fin.castAdd G.m p.2)) ++
    (List.finRange n).map fun v => (Fin.castAdd G.m v, Fin.castAdd G.m v)

open Classical in
/-- The number of sets `A ⊆ E(G)` with `κ(A) = h` such that the two vertices of every pair of `D` lie
in one component of `(V(G), A)`. -/
noncomputable def count (D : List (Fin n × Fin n)) (h : ℤ) : ℕ :=
  (Finset.univ.filter fun A : Finset (Fin G.m) =>
    (costOf κ A : ℤ) = h ∧ ∀ p ∈ D, (G.spanning A).Reachable p.1 p.2).card

end SteinerEdges

/-- **cor:steiner-forest-edges**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof (technical-report version; journal table `tab:enc-connected`): "Apply the second bound
of thm:steiner-forest to the simple graph `G'` with vertex set `V(G) ∪ E(G)` in which every edge `e`
of `G` is adjacent to its ends, with cost `0` at the vertices of `G` and `κ_e` at `e`, and to the
pairs of `D` and the pairs `{v,v}` for `v ∈ V(G)`. A set that connects these pairs is `V(G) ∪ A` for
some `A ⊆ E(G)`, of cost `Σ_{e∈A} κ_e`, and the components of `G'[V(G) ∪ A]` are those of `(V(G),A)`
… The graph `G'` has `n+m` vertices, `2m` edges and costs at most `n^C ≤ (n+m)^C`."

Formal: for every multigraph with edge costs `≤ n^C` and list `D` of pairs, the count equals the count
of thm:steiner-forest for `G'`, its costs and the pairs of the proof; `G'` has `n+m` vertices, at most
`2m` edges and costs `≤ (n+m)^C`.

Deviations. (a) The graph may have loops and parallel edges (`Multigraph`, DESIGN.md §3.4); a loop
`e` at `v` makes `e` adjacent to `v` only (so `G'` has at most `2m` edges). -/
def CorSteinerForestEdgesR : Prop :=
  ∀ (C n : ℕ) (G : Multigraph n) (κ : Fin G.m → ℕ) (D : List (Fin n × Fin n)), CostsBounded κ n C →
    (∀ h : ℤ, SteinerEdges.count G κ D h =
      Steiner.count (SteinerEdges.subdiv G κ) (SteinerEdges.pairs G D) h) ∧
    (SteinerEdges.subdiv G κ).n = n + G.m ∧ (SteinerEdges.subdiv G κ).m ≤ 2 * G.m ∧
    CostsBounded (SteinerEdges.subdiv G κ).κ (n + G.m) C

/-- The problem of cor:steiner-forest-edges: multigraph, edge costs, pairs, `h`. -/
noncomputable def steinerEdgesProblem : Problem where
  Inp := Σ n : ℕ, Σ G : Multigraph n, (Fin G.m → ℕ) × List (Fin n × Fin n) × ℤ
  Out := ℕ
  spec x := SteinerEdges.count x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  size x := x.1 + 1 + x.2.1.m * (2 * Nat.size x.1 + 2) + (∑ e, Nat.size (x.2.2.1 e)) +
    x.2.2.2.1.length * (2 * Nat.size x.1 + 2) + intBits x.2.2.2.2

/-- **cor:steiner-forest-edges** (edge-weighted Steiner forests). Tier **T** (stated, not to be
proved in this model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `G` be a graph with `n` vertices, `m` edges and edge costs, and let `D` be a set of pairs
of vertices. For every integer `h`, the number of sets `A ⊆ E(G)` with `κ(A) = h` such that the two
vertices of every pair of `D` lie in one component of `(V(G),A)` can be computed in polynomial space
and time `2^{O(τ(n+m))}`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, the bound on the inputs with edge costs `≤ n^C`, `D`
without repetitions and `0 ≤ h ≤ m n^C`.

Deviations: (a) of `CorSteinerForestEdgesR`, (a) of `ThmSteinerForest`; common ones. -/
def CorSteinerForestEdges (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    M.WithinExp steinerEdgesProblem
      {x | CostsBounded x.2.2.1 x.1 C ∧ x.2.2.2.1.Nodup ∧ 0 ≤ x.2.2.2.2 ∧
        x.2.2.2.2 ≤ (x.2.1.m : ℤ) * (x.1 : ℤ) ^ C}
      (fun x => tau (x.1 + x.2.1.m))

/-! ## cor:steiner-cost-values -/

namespace SteinerCost

variable (X : VGraph) (r : ℕ) (ecl : Sym2 (Fin X.n) → Fin r)

/-- `G_i = (V(G), E_1 ∪ ⋯ ∪ E_i)`, for the partition of the edges given by the class map `ecl`
(class `i` counted from `0`). -/
def Gi (i : Fin r) : SimpleGraph (Fin X.n) :=
  SimpleGraph.fromRel fun u v => X.G.Adj u v ∧ ecl s(u, v) ≤ i

/-- The classes kept by the construction: the nonempty `E_i`, and the last class. -/
def kept : List (Fin r) :=
  (List.finRange r).filter fun i =>
    decide (∃ u v, X.G.Adj u v ∧ ecl s(u, v) = i) || decide ((i : ℕ) + 1 = r)

/-- **The instance of the proof of cor:steiner-cost-values (i)**: variables `x_v`, no constraints, no
clauses, `V = V(G)`, `θ = 1`, the costs `κ_v`, the family `𝓕 ∪ {{v} : v ∈ K}`, and the graphs `G_i` for
the kept classes `i`, with `x_v` the variable of `v` in every graph. -/
noncomputable def data (K : Finset (Fin X.n)) (𝓕 : List (Finset (Fin X.n))) :
    VEData (kept X r ecl).length :=
  ⟨⟨{ I := ⟨X.n, []⟩
      clauses := []
      nv := fun _ => X.n
      G := fun j => Gi X r ecl ((kept X r ecl).get j)
      dec := fun _ => Classical.decRel _
      var := fun _ v => v }, []⟩,
    X.n, fun v => v, true, 𝓕 ++ singles K, X.κ⟩

/-- `a_{i-1}`, with `a_0 = s` (classes counted from `0`). -/
def aPrev {α : Type} (s : α) (a : Fin r → α) (i : Fin r) : α :=
  if h : (i : ℕ) = 0 then s else a ⟨i - 1, by have := i.isLt; omega⟩

open Classical in
/-- The number of sets `U ⊇ K` meeting every set of `𝓕` with `|U| = s`, `κ(U) = h` and
`k(G_i[U]) = a_i` for every `i`. -/
noncomputable def count (K : Finset (Fin X.n)) (𝓕 : List (Finset (Fin X.n))) (s h : ℤ)
    (a : Fin r → ℤ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin X.n) =>
    K ⊆ U ∧ (∀ F ∈ 𝓕, (U ∩ F).Nonempty) ∧ (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧
      ∀ i, (kInd (Gi X r ecl i) (U : Set (Fin X.n)) : ℤ) = a i).card

open Classical in
/-- The total costs of the trees in `G` that contain `K` and meet every set of `𝓕`: vertex costs plus
the cost `w_i` of every edge of class `i`. -/
noncomputable def treeCosts (K : Finset (Fin X.n)) (𝓕 : List (Finset (Fin X.n))) (w : Fin r → ℝ) :
    Set ℝ :=
  {x | ∃ H : X.G.Subgraph, H.coe.IsTree ∧ (↑K : Set (Fin X.n)) ⊆ H.verts ∧
    (∀ F ∈ 𝓕, ∃ v ∈ F, v ∈ H.verts) ∧
    x = (costOf X.κ (Finset.univ.filter (· ∈ H.verts)) : ℝ) +
      ∑ e ∈ (Finset.univ.filter (· ∈ H.edgeSet) : Finset (Sym2 (Fin X.n))), w (ecl e)}

/-- The values `h + Σ_i w_i (a_{i-1} - a_i)` (`a_0 = s`) of the tuples `(s, h, a_1, …, a_r)` with
`a_r = 1` whose count in (i) is nonzero. -/
def tupleValues (K : Finset (Fin X.n)) (𝓕 : List (Finset (Fin X.n))) (w : Fin r → ℝ) : Set ℝ :=
  {x | ∃ (s h : ℕ) (a : Fin r → ℕ), (∀ i : Fin r, (i : ℕ) + 1 = r → a i = 1) ∧
    count X r ecl K 𝓕 s h (fun i => a i) ≠ 0 ∧
    x = (h : ℝ) + ∑ i, w i * (((aPrev r s a i : ℕ) : ℝ) - (a i : ℝ))}

end SteinerCost

/-- **cor:steiner-cost-values (i)**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof (technical-report version; journal table `tab:enc-connected`): "If `E_i = ∅`, then
`G_i = G_{i-1}`, where `G_0 = (V(G), ∅)` has `k(G_0[U]) = |U|`, so the number is `0` unless
`a_i = a_{i-1}` (with `a_0 = s`), and then it is the number for the partition without `E_i` and the
tuple without `a_i` … So we may assume that every `E_i` is nonempty, and hence `r ≤ n²`. … The number
is `Φ_𝓘(s,h,a_1,…,a_r)` … for the instance with no constraints, `V = V(G)`, `θ = 1`, the costs `κ_v`,
the family `𝓕 ∪ {{v} : v ∈ K}`, `t = r` and the graphs `G_1, …, G_r` … Here `L = 0` and
`S ≤ (r+2)n + |𝓕| ≤ 3(rn+|𝓕|)`."

Formal: for fixed `C ≥ 1` there is `c` such that for every graph with costs `≤ n^C`, `r ≥ 1`, class
map `ecl` (the partition `E_1, …, E_r`: edge `uv` lies in `E_{ecl(uv)+1}`), `K` and `𝓕`: the count is
`0` unless `a_i = a_{i-1}` for every class `i` that is not kept, and is then `Φ(s, h, (a_i)_{i kept})`;
the number `t` of kept classes satisfies `1 ≤ t ≤ r` and `t ≤ m + 1`; `S ≤ 3(rn + |𝓕|)`, `tn ≤ S`; and
the instance satisfies the hypotheses of (i) with `B = 1` (for `n ≥ 1`).

Deviations. (a) The classes kept are the nonempty classes *and the last class* (so that `t ≥ 1`, as
lem:vertex-encoding requires, also when `G` has no edge); hence `t ≤ m + 1` instead of `r ≤ n²`.
(b) The partition is a class map on `Sym2 (Fin n)` (only its values on edges matter). -/
def CorSteinerCostValuesR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ (X : VGraph) (r : ℕ) (ecl : Sym2 (Fin X.n) → Fin r)
    (K : Finset (Fin X.n)) (𝓕 : List (Finset (Fin X.n))), 1 ≤ r → CostsBounded X.κ X.n C →
    (∀ (s h : ℤ) (a : Fin r → ℤ),
      (SteinerCost.count X r ecl K 𝓕 s h a : ℚ) =
        if ∀ i, i ∉ SteinerCost.kept X r ecl → a i = SteinerCost.aPrev r s a i then
          (SteinerCost.data X r ecl K 𝓕).Phi s h (fun j => a ((SteinerCost.kept X r ecl).get j))
        else 0) ∧
    1 ≤ (SteinerCost.kept X r ecl).length ∧ (SteinerCost.kept X r ecl).length ≤ r ∧
    (SteinerCost.kept X r ecl).length ≤ X.m + 1 ∧
    (SteinerCost.data X r ecl K 𝓕).S ≤ 3 * (r * X.n + 𝓕.length) ∧
    (SteinerCost.kept X r ecl).length * X.n ≤ (SteinerCost.data X r ecl K 𝓕).S ∧
    (1 ≤ X.n → VEOk 1 C c (SteinerCost.data X r ecl K 𝓕))

/-- **cor:steiner-cost-values (i)**, exponent arithmetic. Tier **M**.

Paper's proof: "We show `rℓ(S) = O(τ̂(S))`; as `τ̂(S) ≥ S/√ℓ(S)`, it suffices that
`rℓ(S)^{3/2} = O(S)`. If `ℓ(S)^{3/2} ≤ n`, then `rℓ(S)^{3/2} ≤ rn ≤ S`. Otherwise `r ≤ n² < ℓ(S)³`, so
`rℓ(S)^{3/2} < ℓ(S)^{9/2} = O(2^{ℓ(S)}) = O(S)`."

Formal: there is `K > 0` such that `t ℓ(S) ≤ K τ̂(S)` for all `n ≥ 1`, `1 ≤ t ≤ n² + 1` and `S ≥ tn`
(`t` the number of graphs of the instance, `≤ m + 1 ≤ n² + 1` by `CorSteinerCostValuesR`).

Deviations. (a) `t ≤ n² + 1` instead of `r ≤ n²` (deviation (a) of `CorSteinerCostValuesR`). -/
def CorSteinerCostValuesExpM : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ t n S : ℕ, 1 ≤ n → 1 ≤ t → t ≤ n ^ 2 + 1 → t * n ≤ S →
    (t : ℝ) * ell S ≤ K * tauHat S

/-- **cor:steiner-cost-values (ii)**. Tier **M**. Does not depend on `TandonHyp`.

Paper: "(ii) If `w_1 < ⋯ < w_r` are real numbers and every edge of `E_i` has cost `w_i`, then the least
total vertex and edge cost of a tree in `G` that contains `K` and meets every set of `𝓕` equals the
least value of `h + Σ_{i=1}^r w_i(a_{i-1} - a_i)`, where `a_0 = s`, over the tuples
`(s,h,a_1,…,a_r)` with `a_r = 1` whose number in (i) is nonzero."

Formal: for `r ≥ 1` and strictly increasing `w`, a real `x` is the least element of the set of costs
of such trees (subgraphs `H` of `G` with `H.coe.IsTree`) iff it is the least element of the set of
tuple values. (Both sets are finite, so this says: both are empty, or both have a least element and
the two least elements are equal.)

Deviations. (a) "Least value" is `IsLeast`; tuples range over natural numbers (a nonzero count
forces `s, h, a_i ≥ 0`). -/
def CorSteinerCostValuesII : Prop :=
  ∀ (X : VGraph) (r : ℕ) (ecl : Sym2 (Fin X.n) → Fin r) (K : Finset (Fin X.n))
    (𝓕 : List (Finset (Fin X.n))) (w : Fin r → ℝ), 1 ≤ r → StrictMono w →
    ∀ x : ℝ, IsLeast (SteinerCost.treeCosts X r ecl K 𝓕 w) x ↔
      IsLeast (SteinerCost.tupleValues X r ecl K 𝓕 w) x

/-- The problem of cor:steiner-cost-values (i): graph, `r`, class map, `K`, `𝓕`, `(s, h, a)`. -/
noncomputable def steinerCostProblem : Problem where
  Inp := Σ X : VGraph, Σ r : ℕ, (Sym2 (Fin X.n) → Fin r) × Finset (Fin X.n) ×
    List (Finset (Fin X.n)) × ℤ × ℤ × (Fin r → ℤ)
  Out := ℕ
  spec x := SteinerCost.count x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
    x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2
  size x := x.1.len + x.2.1 + x.1.n ^ 2 * (Nat.size x.2.1 + 1) + x.1.n + famLen x.2.2.2.2.1 +
    intBits x.2.2.2.2.2.1 + intBits x.2.2.2.2.2.2.1 + ∑ i, intBits (x.2.2.2.2.2.2.2 i)

/-- **cor:steiner-cost-values (i)** (few edge costs). Tier **T** (stated, not to be proved in this
model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `r ≥ 1`. Let `G` be a simple graph with `n` vertices and vertex costs, whose edge set is
partitioned into sets `E_1, …, E_r`, let `K ⊆ V(G)`, and let `𝓕` be a family of sets of vertices of
`G`. For `i ∈ [r]` let `G_i = (V(G), E_1 ∪ ⋯ ∪ E_i)`. (i) For all integers `s`, `h` and `a_1, …, a_r`,
the number of sets `U ⊆ V(G)` that contain `K`, meet every set of `𝓕` and have `|U| = s`, `κ(U) = h`
and `k(G_i[U]) = a_i` for every `i ∈ [r]` can be computed in polynomial space and time
`2^{O(τ̂(rn+|𝓕|))}`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, the bound `2^{O(τ̂(rn+|𝓕|))}` on the inputs with `n ≥ 1`,
`r ≥ 1`, costs `≤ n^C`, `0 ≤ s ≤ n`, `0 ≤ h ≤ n^{C+1}`, `0 ≤ a_i ≤ n` (`r` is not fixed).

Deviations: (b) of `CorSteinerCostValuesR`; common ones. (c) `n ≥ 1`: for `n = 0` the input has
`r` entries `a_i` while the bound `τ̂(|𝓕|)` does not grow with `r` (the case `n = 0` is trivial). -/
def CorSteinerCostValuesI (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    M.WithinExp steinerCostProblem
      {x | 1 ≤ x.1.n ∧ 1 ≤ x.2.1 ∧ CostsBounded x.1.κ x.1.n C ∧ 0 ≤ x.2.2.2.2.2.1 ∧ x.2.2.2.2.2.1 ≤ x.1.n ∧
        0 ≤ x.2.2.2.2.2.2.1 ∧ x.2.2.2.2.2.2.1 ≤ (x.1.n : ℤ) ^ (C + 1) ∧
        ∀ i, 0 ≤ x.2.2.2.2.2.2.2 i ∧ x.2.2.2.2.2.2.2 i ≤ x.1.n}
      (fun x => tauHat (x.2.1 * x.1.n + x.2.2.2.2.1.length))

/-! ## cor:oct -/

/-- The three counts of cor:oct: all sets, independent sets, connected sets. -/
inductive OctMode
  | plain
  | indep
  | conn
  deriving DecidableEq

namespace Oct

variable (X : VGraph)

/-- The constraint of `v` on `x_v, x^0_v, x^1_v`: `1` if all three are `0`, or if `x_v = 1` and exactly
one of `x^0_v, x^1_v` is `1`. -/
def tri {q : ℕ} (x x0 x1 : Fin q) (v : Fin X.n) : BoolConstraint (q * X.n) ℚ :=
  bcOf {xq x v, xq x0 v, xq x1 v} fun B =>
    if (!B (xq x v) && !B (xq x0 v) && !B (xq x1 v)) || (B (xq x v) && (B (xq x0 v) != B (xq x1 v)))
    then 1 else 0

/-- The clauses `¬x^0_u ∨ ¬x^0_v` and `¬x^1_u ∨ ¬x^1_v` for every edge `uv`. -/
def colourClauses {q : ℕ} (x0 x1 : Fin q) : List (Clause (q * X.n)) :=
  (edgeList X.G).flatMap fun e =>
    [⟨xq x0 e.1, false, xq x0 e.2, false⟩, ⟨xq x1 e.1, false, xq x1 e.2, false⟩]

/-- The clauses `x_u ∨ x_v` for every edge `uv` (independent sets `U = {v : x_v = 0}`). -/
def indepClauses {q : ℕ} (x : Fin q) : List (Clause (q * X.n)) :=
  (edgeList X.G).map fun e => ⟨xq x e.1, true, xq x e.2, true⟩

/-- **The instance of the proof of cor:oct** (first and second number): variables `x_v = (0,v)`,
`x^0_v = (1,v)`, `x^1_v = (2,v)`, the constraints `tri`, the colour clauses (and for independent sets
the clauses `x_u ∨ x_v`), `V = V(G)`, `θ = 0` (`U = {v : x_v = 0}`), `𝓕 = ∅`, the costs, and the graph
`G` with the variables `x_v`. -/
def data1 (indep : Bool) : VEData 1 :=
  ⟨⟨{ I := ⟨3 * X.n, (List.finRange X.n).map (tri X 0 1 2)⟩
      clauses := colourClauses X (1 : Fin 3) 2 ++ (if indep then indepClauses X (0 : Fin 3) else [])
      nv := fun _ => X.n
      G := fun _ => X.G
      dec := fun _ => X.dec
      var := fun _ v => xq (0 : Fin 3) v }, []⟩,
    X.n, xq (0 : Fin 3), false, [], X.κ⟩

/-- **The instance of the proof of cor:oct** (third number): `data1` with a variable `x'_v = (3,v)`
and the constraint `1[x_v ≠ x'_v]` for every `v`, `t = 2`, and `G_2 = G` with the variables `x'_v`. -/
def data3 : VEData 2 :=
  ⟨⟨{ I := ⟨4 * X.n, (List.finRange X.n).map (tri X 0 1 2) ++
          (List.finRange X.n).map fun v => bcOf {xq (0 : Fin 4) v, xq (3 : Fin 4) v} fun B =>
            if B (xq (0 : Fin 4) v) != B (xq (3 : Fin 4) v) then 1 else 0⟩
      clauses := colourClauses X (1 : Fin 4) 2
      nv := fun _ => X.n
      G := fun _ => X.G
      dec := fun _ => X.dec
      var := fun i v => if i = 0 then xq (0 : Fin 4) v else xq (3 : Fin 4) v }, []⟩,
    X.n, xq (0 : Fin 4), false, [], X.κ⟩

/-- The condition of the mode on `U`. -/
def ModeCond : OctMode → Finset (Fin X.n) → Prop
  | .plain, _ => True
  | .indep, U => ∀ u ∈ U, ∀ v ∈ U, ¬ X.G.Adj u v
  | .conn, U => X.Conn U

open Classical in
/-- The number of sets `U` with `|U| = s`, `κ(U) = h`, `G - U` bipartite, and of the mode. -/
noncomputable def count (md : OctMode) (s h : ℤ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin X.n) =>
    (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧
      (X.G.induce ((Uᶜ : Finset (Fin X.n)) : Set (Fin X.n))).Colorable 2 ∧ ModeCond X md U).card

end Oct

/-- **cor:oct**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof (technical-report version; journal table `tab:enc-connected`): "Take three variables
`x_v`, `x^0_v` and `x^1_v` for every vertex `v`, with a constraint … For every edge `uv`, add the clauses
`¬x^0_u ∨ ¬x^0_v` and `¬x^1_u ∨ ¬x^1_v`. Let `U` be the set of vertices `v` with `x_v = 0`. … There are
`2^{k(G-U)}` of them if `G-U` is bipartite … In lem:vertex-encoding with `V = V(G)`, `θ = 0`, the costs
`κ_v`, `𝓕 = ∅` and the graph `G` with the variables `x_v` … `Σ_a 2^{-a} Φ_𝓘(s,h,a)` is the first
number. Here `|X| = 3n`, `L = 3n` and `S = 7n` … For the independent sets `U`, add the clause
`x_u ∨ x_v` for every edge `uv`. For the sets `U` that induce a connected subgraph, add for every
vertex `v` a variable `x'_v` and a constraint on `x_v` and `x'_v` with value `1` if `x_v ≠ x'_v` … and
take `t = 2`, with the graph `G` with the variables `x'_v` as `G_2`; the number is
`Σ_a 2^{-a} Φ_𝓘(s,h,a,1)`. Here `|X| = 4n`, `L = 5n` and `S = 11n`."

Formal: for fixed `C ≥ 1` there is `c` such that for every graph with costs `≤ n^C` and all `s, h`:
the first and second numbers are `Σ_{a ≤ n} 2^{-a} Φ(s, h, a)` of `data1`, the third is
`Σ_{a ≤ n} 2^{-a} Φ(s, h, (a, 1))` of `data3`; `data1` has `S = 7n`, `data3` has `S = 11n`, and both
satisfy the hypotheses of (i) with `B = 3` (for `n ≥ 1`).

Deviations: none beyond the common ones. -/
def CorOctR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ X : VGraph, CostsBounded X.κ X.n C →
    (∀ (indep : Bool) (s h : ℤ),
      (Oct.count X (if indep then .indep else .plain) s h : ℚ) =
        ∑ a ∈ Finset.range (X.n + 1), ((2 : ℚ) ^ a)⁻¹ * (Oct.data1 X indep).Phi s h ![(a : ℤ)]) ∧
    (∀ s h : ℤ, (Oct.count X .conn s h : ℚ) =
      ∑ a ∈ Finset.range (X.n + 1), ((2 : ℚ) ^ a)⁻¹ * (Oct.data3 X).Phi s h ![(a : ℤ), 1]) ∧
    (∀ indep : Bool, (Oct.data1 X indep).S = 7 * X.n ∧ (1 ≤ X.n → VEOk 3 C c (Oct.data1 X indep))) ∧
    (Oct.data3 X).S = 11 * X.n ∧ (1 ≤ X.n → VEOk 3 C c (Oct.data3 X))

/-- The problem of cor:oct: graph, mode, `(s, h)`. -/
noncomputable def octProblem : Problem where
  Inp := VGraph × OctMode × ℤ × ℤ
  Out := ℕ
  spec x := Oct.count x.1 x.2.1 x.2.2.1 x.2.2.2
  size x := x.1.len + 2 + intBits x.2.2.1 + intBits x.2.2.2

/-- **cor:oct** (odd cycle transversals). Tier **T** (stated, not to be proved in this model).
**Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `G` be a simple graph with `n` vertices and vertex costs. For all integers `s` and `h`,
each of the following numbers can be computed in polynomial space and time `2^{O(τ̂(n))}`: the number
of sets `U ⊆ V(G)` with `|U| = s` and `κ(U) = h` for which `G-U` is bipartite; the number of those sets
`U` that are independent in `G`; the number of those sets `U` that are nonempty and induce a connected
subgraph of `G`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, the bound on the inputs with costs `≤ n^C`, `0 ≤ s ≤ n`,
`0 ≤ h ≤ n^{C+1}`.

Deviations: common ones. -/
def CorOct (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    M.WithinExp octProblem
      {x | CostsBounded x.1.κ x.1.n C ∧ 0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.1.n ∧ 0 ≤ x.2.2.2 ∧
        x.2.2.2 ≤ (x.1.n : ℤ) ^ (C + 1)}
      (fun x => tauHat x.1.n)

/-! ## cor:connected-separators -/

namespace Sep

variable (X : VGraph)

/-- The constraint of `v` on `x_v = (0,v)` and `x'_v = (1,v)`: `1[x_v ≠ x'_v]`, and for `v ∈ T` also `0`
if `x_v = 1` (and `x'_v = 0`). -/
def pairCons (T : Finset (Fin X.n)) (v : Fin X.n) : BoolConstraint (2 * X.n) ℚ :=
  bcOf {xq (0 : Fin 2) v, xq (1 : Fin 2) v} fun B =>
    if (B (xq (0 : Fin 2) v) != B (xq (1 : Fin 2) v)) && !(decide (v ∈ T) && B (xq (0 : Fin 2) v))
    then 1 else 0

/-- The vertices `t_1 < ⋯ < t_p` of `T` in increasing order. -/
def listT (T : Finset (Fin X.n)) : List (Fin X.n) := (List.finRange X.n).filter (· ∈ T)

/-- The path `t_1 t_2 ⋯ t_p` on `T` (in increasing order) as a graph. -/
def pathT (T : Finset (Fin X.n)) : SimpleGraph (Fin X.n) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈ (listT X T).zip (listT X T).tail

/-- **The instance of the proof of cor:connected-separators** (first number): variables `x_v`, `x'_v`,
the constraints `1[x_v ≠ x'_v]`, no clauses, `V = V(G)`, `θ = 1`, `𝓕 = ∅`, the costs, `G_1 = G` with the
variables `x_v` and `G_2 = G` with the variables `x'_v`. -/
def data1 : VEData 2 :=
  ⟨⟨{ I := ⟨2 * X.n, (List.finRange X.n).map (pairCons X ∅)⟩
      clauses := []
      nv := fun _ => X.n
      G := fun _ => X.G
      dec := fun _ => X.dec
      var := fun i v => if i = 0 then xq (0 : Fin 2) v else xq (1 : Fin 2) v }, []⟩,
    X.n, xq (0 : Fin 2), true, [], X.κ⟩

/-- **The instance of the proof** (second number): the constraints of `T`, and as `G_3` the graph `G`
plus the path `t_1 ⋯ t_p`, with the variables `x'_v`. -/
noncomputable def data2 (T : Finset (Fin X.n)) : VEData 3 :=
  ⟨⟨{ I := ⟨2 * X.n, (List.finRange X.n).map (pairCons X T)⟩
      clauses := []
      nv := fun _ => X.n
      G := fun i => if i = 2 then X.G ⊔ pathT X T else X.G
      dec := fun _ => Classical.decRel _
      var := fun i v => if i = 0 then xq (0 : Fin 2) v else xq (1 : Fin 2) v }, []⟩,
    X.n, xq (0 : Fin 2), true, [], X.κ⟩

open Classical in
/-- The number of sets `U` with `|U| = s`, `κ(U) = h`, `k(G[U]) = a` and `k(G - U) = b`. -/
noncomputable def count1 (s h a b : ℤ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin X.n) =>
    (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧ (kInd X.G (U : Set (Fin X.n)) : ℤ) = a ∧
      (kInd X.G ((Uᶜ : Finset (Fin X.n)) : Set (Fin X.n)) : ℤ) = b).card

open Classical in
/-- The number of sets `U ⊆ V(G) ∖ T` with `|U| = s`, `κ(U) = h`, `k(G[U]) = a`, such that the vertices of
`T` lie in `|T|` different components of `G - U`. -/
noncomputable def count2 (T : Finset (Fin X.n)) (s h a : ℤ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin X.n) =>
    Disjoint U T ∧ (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧
      (kInd X.G (U : Set (Fin X.n)) : ℤ) = a ∧
      ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → ∀ (ht : t ∈ Uᶜ) (ht' : t' ∈ Uᶜ),
        ¬ (X.G.induce ((Uᶜ : Finset (Fin X.n)) : Set (Fin X.n))).Reachable ⟨t, ht⟩ ⟨t', ht'⟩).card

end Sep

/-- **cor:connected-separators**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof (technical-report version; journal table `tab:enc-connected`): "Take two variables
`x_v` and `x'_v` for every vertex `v`, with a constraint on them that has value `1` if `x_v ≠ x'_v` and
value `0` otherwise; for the second number, the constraints of the vertices `v ∈ T` have value `0`
also if `x_v = 1` and `x'_v = 0`. … Apply lem:vertex-encoding with `V = V(G)`, `θ = 1`, the costs `κ_v`,
`𝓕 = ∅`, the graph `G` with the variables `x_v` as `G_1` and the graph `G` with the variables `x'_v` as
`G_2`. The first number is `Φ_𝓘(s,h,a,b)`; … `S = 6n`. For the second number, write
`T = {t_1, …, t_p}` and add as `G_3` the graph obtained from `G` by adding the edges `t_i t_{i+1}` …
with the variables `x'_v`; … `S = 7n`. … So the number is the sum of `Φ_𝓘(s,h,a,c,c-p+1)` over `c ≥ 1`."

Formal: for fixed `C ≥ 1` there is `c` such that for every graph with costs `≤ n^C`: the first number
is `Φ(s, h, (a, b))` of `data1`, which has `S = 6n` and satisfies the hypotheses of (i) with `B = 2`
(for `n ≥ 1`); for every `T` with `p = |T| ≥ 2` pairwise nonadjacent vertices, the second number is
`Σ_{c = 1}^{n} Φ(s, h, (a, c, c - p + 1))` of `data2 T`, which has `S = 7n` and satisfies the same
hypotheses.

Deviations. (a) `t_1, …, t_p` are the vertices of `T` in increasing order. -/
def CorConnectedSeparatorsR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ X : VGraph, CostsBounded X.κ X.n C →
    (∀ s h a b : ℤ, (Sep.count1 X s h a b : ℚ) = (Sep.data1 X).Phi s h ![a, b]) ∧
    (Sep.data1 X).S = 6 * X.n ∧ (1 ≤ X.n → VEOk 2 C c (Sep.data1 X)) ∧
    ∀ T : Finset (Fin X.n), 2 ≤ T.card → (∀ u ∈ T, ∀ v ∈ T, ¬ X.G.Adj u v) →
      (∀ s h a : ℤ, (Sep.count2 X T s h a : ℚ) =
        ∑ q ∈ Finset.Icc 1 X.n, (Sep.data2 X T).Phi s h ![a, (q : ℤ), (q : ℤ) - T.card + 1]) ∧
      (Sep.data2 X T).S = 7 * X.n ∧ (1 ≤ X.n → VEOk 2 C c (Sep.data2 X T))

/-- The problem of the first number of cor:connected-separators: graph, `(s, h, a, b)`. -/
noncomputable def sep1Problem : Problem where
  Inp := VGraph × ℤ × ℤ × ℤ × ℤ
  Out := ℕ
  spec x := Sep.count1 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  size x := x.1.len + intBits x.2.1 + intBits x.2.2.1 + intBits x.2.2.2.1 + intBits x.2.2.2.2

/-- The problem of the second number: graph, `T`, `(s, h, a)`. -/
noncomputable def sep2Problem : Problem where
  Inp := Σ X : VGraph, Finset (Fin X.n) × ℤ × ℤ × ℤ
  Out := ℕ
  spec x := Sep.count2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  size x := x.1.len + x.1.n + intBits x.2.2.1 + intBits x.2.2.2.1 + intBits x.2.2.2.2

/-- **cor:connected-separators** (vertex separators and multiway cuts). Tier **T** (stated, not to
be proved in this model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `G` be a simple graph with `n` vertices and vertex costs. For all integers `s`, `h`, `a` and
`b`, each of the following numbers can be computed in polynomial space and time `2^{O(τ̂(n))}`: the
number of sets `U ⊆ V(G)` with `|U| = s` and `κ(U) = h` for which `G[U]` has exactly `a` components and
`G-U` exactly `b` components; for a set `T` of `p ≥ 2` pairwise nonadjacent vertices, the number of sets
`U ⊆ V(G) ∖ T` with `|U| = s` and `κ(U) = h` for which `G[U]` has exactly `a` components and the vertices
of `T` lie in `p` different components of `G-U`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, the bound for both problems on the inputs with costs
`≤ n^C`, indices `s, a, b ∈ {0, …, n}`, `0 ≤ h ≤ n^{C+1}`, and (second number) `|T| ≥ 2` pairwise
nonadjacent.

Deviations: common ones. -/
def CorConnectedSeparators (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    M.WithinExp sep1Problem
        {x | CostsBounded x.1.κ x.1.n C ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ x.1.n ∧ 0 ≤ x.2.2.1 ∧
          x.2.2.1 ≤ (x.1.n : ℤ) ^ (C + 1) ∧ 0 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ x.1.n ∧ 0 ≤ x.2.2.2.2 ∧
          x.2.2.2.2 ≤ x.1.n}
        (fun x => tauHat x.1.n) ∧
      M.WithinExp sep2Problem
        {x | CostsBounded x.1.κ x.1.n C ∧ 2 ≤ x.2.1.card ∧
          (∀ u ∈ x.2.1, ∀ v ∈ x.2.1, ¬ x.1.G.Adj u v) ∧ 0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.1.n ∧
          0 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ (x.1.n : ℤ) ^ (C + 1) ∧ 0 ≤ x.2.2.2.2 ∧ x.2.2.2.2 ≤ x.1.n}
        (fun x => tauHat x.1.n)

/-! ## cor:connected-local -/

namespace Local

variable (X : VGraph)

/-- The constraint of a pair `(R, 𝒜)`: value `1[{v ∈ R : x_v = 1} ∈ 𝒜]` on the variables of `R`. -/
def respC (p : Finset (Fin X.n) × Finset (Finset (Fin X.n))) : BoolConstraint X.n ℚ :=
  bcOf p.1 fun B => if p.1.filter (fun v => B v = true) ∈ p.2 then 1 else 0

/-- **The instance of the proof of cor:connected-local**: variables `x_v`, no constraints counted in
`L`, no clauses, the graph `G`, `V = V(G)`, `θ = 1`, `𝓕 = ∅`, the costs, and in `𝒞_k`, for every pair
`(R, 𝒜)`, the constraint on `{x_v : v ∈ R}` with value `1[{v ∈ R : x_v = 1} ∈ 𝒜]`. -/
def data (𝓡 : List (Finset (Fin X.n) × Finset (Finset (Fin X.n)))) : VEData 1 :=
  ⟨⟨X.graphData [] [], 𝓡.map (respC X)⟩, X.n, fun v => v, true, [], X.κ⟩

/-- The hypotheses on `𝓡` for fixed `k`: a set (no repetition) of pairs `(R, 𝒜)` with `|R| ≤ k` and
`𝒜` a set of subsets of `R`. -/
def LocalOk (k : ℕ) (𝓡 : List (Finset (Fin X.n) × Finset (Finset (Fin X.n)))) : Prop :=
  𝓡.Nodup ∧ ∀ p ∈ 𝓡, p.1.card ≤ k ∧ p.2 ⊆ p.1.powerset

open Classical in
/-- The number of sets `U` with `|U| = s`, `κ(U) = h`, `G[U]` connected, respecting every pair of `𝓡`
(`U ∩ R ∈ 𝒜`). -/
noncomputable def count (𝓡 : List (Finset (Fin X.n) × Finset (Finset (Fin X.n)))) (s h : ℤ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin X.n) =>
    (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧ X.Conn U ∧ ∀ p ∈ 𝓡, U ∩ p.1 ∈ p.2).card

end Local

/-- **cor:connected-local**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof (technical-report version; journal table `tab:enc-connected`): "As there are at most
`(n+1)^k` sets `R` and `2^{2^k}` sets `𝒜` for each, `|𝓡| ≤ (n+1)^k 2^{2^k}`. Take a variable `x_v` for
every vertex `v` … and for every pair `(R,𝒜) ∈ 𝓡` add a constraint on the variables `x_v` with
`v ∈ R`, with value `1[{v ∈ R : x_v = 1} ∈ 𝒜]`. These constraints form a set `𝒞_k` as in (ii), and their
product is `1` if `U` respects every pair and `0` otherwise. So the number is `Φ_𝓘(s,h,1)` … The
instance has `n` variables, no clauses, no constraints outside `𝒞_k` and an encoding of length
`n^{O(1)}`, so `S = 2n` and (ii) applies."

Formal: for fixed `k ≥ 2` and `C ≥ 1` there is `c` such that for every graph with costs `≤ n^C` and
every `𝓡` as in `LocalOk k`: the count is `Φ(s, h, 1)` for `s ≥ 1`; `𝒞_k` is `0/1`-valued of arity
`≤ k`; `S = 2n`; and (for `n ≥ 1`) the hypotheses of (i)/(ii) hold with `B = 1`.

Deviations: none beyond the common ones. -/
def CorConnectedLocalR : Prop :=
  ∀ k C : ℕ, 2 ≤ k → 1 ≤ C → ∃ c : ℕ, ∀ (X : VGraph)
    (𝓡 : List (Finset (Fin X.n) × Finset (Finset (Fin X.n)))), CostsBounded X.κ X.n C →
    Local.LocalOk X k 𝓡 →
    (∀ s h : ℤ, 1 ≤ s → (Local.count X 𝓡 s h : ℚ) = (Local.data X 𝓡).Phi s h (fun _ => 1)) ∧
    (Local.data X 𝓡).Dk.ZeroOne k ∧ (Local.data X 𝓡).S = 2 * X.n ∧
    (1 ≤ X.n → VEOk 1 C c (Local.data X 𝓡))

/-- The problem of cor:connected-local: graph, `𝓡`, `(s, h)`. -/
noncomputable def localProblem : Problem where
  Inp := Σ X : VGraph, List (Finset (Fin X.n) × Finset (Finset (Fin X.n))) × ℤ × ℤ
  Out := ℕ
  spec x := Local.count x.1 x.2.1 x.2.2.1 x.2.2.2
  size x := x.1.len + (x.2.1.map fun p => p.1.card * (Nat.size x.1.n + 1) +
    p.2.card * (p.1.card + 1) + 1).sum + intBits x.2.2.1 + intBits x.2.2.2

/-- **cor:connected-local** (connected sets with bounded conditions). Tier **T** (stated, not to be
proved in this model). **Depends on `TandonHyp`**, and for `k ≥ 3` **on `ThmTandonWidthT`** (through
lem:vertex-encoding (ii), thm:components-clauses and cor:components-width); taken as hypotheses.

Paper: "Let `k ≥ 2` be fixed, let `G` be a simple graph with `n` vertices and vertex costs, and let `𝓡`
be a set of pairs `(R,𝒜)` of a set `R` of at most `k` vertices of `G` and a set `𝒜` of subsets of `R`.
For all integers `s ≥ 1` and `h`, the number of sets `U ⊆ V(G)` with `|U| = s` and `κ(U) = h` for which
`G[U]` is connected and `U` respects every pair of `𝓡` can be computed in polynomial space and in time
`2^{O(ψ_k(n))}` if `k ≥ 3` and `2^{O(τ̂(n))}` if `k = 2`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`: for `k = 2` the bound `2^{O(τ̂(n))}`, and, if also
`ThmTandonWidthT M`, for fixed `k ≥ 3` the bound `2^{O(ψ_k(n))}`, on the inputs with costs `≤ n^C`,
`𝓡` as in `LocalOk k`, `1 ≤ s ≤ n`, `0 ≤ h ≤ n^{C+1}`.

Deviations: common ones. -/
def CorConnectedLocal (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    let F : ℕ → Set localProblem.Inp := fun k => {x | CostsBounded x.1.κ x.1.n C ∧
      Local.LocalOk x.1 k x.2.1 ∧ 1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.1.n ∧ 0 ≤ x.2.2.2 ∧
      x.2.2.2 ≤ (x.1.n : ℤ) ^ (C + 1)}
    M.WithinExp localProblem (F 2) (fun x => tauHat x.1.n) ∧
      (ThmTandonWidthT M → ∀ k : ℕ, 3 ≤ k →
        M.WithinExp localProblem (F k) (fun x => psi k x.1.n))

/-! ## cor:connected-H-free -/

namespace HFree

/-- A finite set of simple graphs, the graph `H` on `Fin q` given as `⟨q, H⟩`. -/
abbrev GraphFam := List (Σ q : ℕ, SimpleGraph (Fin q))

variable (X : VGraph) (𝓗 : GraphFam)

open Classical in
/-- **The pairs of the proof of cor:connected-H-free**: `(R, {A ⊆ R : A ≠ R})` for the sets `R` of
vertices (in the order of the sublists of `0, …, n-1`) such that `G[R]` is isomorphic to (`induced`),
respectively has a spanning subgraph isomorphic to, a graph of `𝓗` with `|R|` vertices. -/
noncomputable def pairs (induced : Bool) : List (Finset (Fin X.n) × Finset (Finset (Fin X.n))) :=
  (((List.finRange X.n).sublists.map List.toFinset).filter fun R : Finset (Fin X.n) =>
      decide (∃ H ∈ 𝓗, R.card = H.1 ∧
        if induced then Nonempty (X.G.induce (R : Set (Fin X.n)) ≃g H.2)
        else ∃ f : Fin H.1 → (R : Set (Fin X.n)), Function.Bijective f ∧
          ∀ a b, H.2.Adj a b → X.G.Adj (f a) (f b))).map
    fun R => (R, R.powerset.erase R)

open Classical in
/-- The number of sets `U` with `|U| = s`, `κ(U) = h`, `G[U]` connected and without an induced
subgraph (`induced`), respectively a subgraph, isomorphic to a graph of `𝓗`. -/
noncomputable def count (induced : Bool) (s h : ℤ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin X.n) =>
    (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧ X.Conn U ∧
      ¬ ∃ H ∈ 𝓗, if induced then Nonempty (H.2 ↪g X.G.induce (U : Set (Fin X.n)))
        else ∃ f : Fin H.1 → (U : Set (Fin X.n)), Function.Injective f ∧
          ∀ a b, H.2.Adj a b → X.G.Adj (f a) (f b)).card

end HFree

/-- **cor:connected-H-free**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof (technical-report version; journal table `tab:enc-connected`): "`G[U]` has an induced
subgraph, respectively a subgraph, isomorphic to a graph of `𝓗` exactly if `U` contains a set `R` of
vertices such that `G[R]` is isomorphic to, respectively has a spanning subgraph isomorphic to, a
graph of `𝓗` with `|R|` vertices. Let `𝓡` consist of the pairs `(R, {A ⊆ R : A ≠ R})` for these sets
`R`; a set `U` respects them exactly if it contains none of them. … cor:connected-local with `k = p`
gives the numbers."

Formal: for every finite list `𝓗` of graphs with at most `p ≥ 2` vertices each, every graph and both
kinds: the count equals the count of cor:connected-local for the pairs of the proof, which satisfy
`LocalOk p`.

Deviations. (a) An induced copy is an embedding `H ↪g G[U]` (injective, adjacency-preserving and
-reflecting); a copy is an injective homomorphism. (b) The identity is stated for every `s, h`. -/
def CorConnectedHFreeR : Prop :=
  ∀ (𝓗 : HFree.GraphFam) (p : ℕ), 2 ≤ p → (∀ H ∈ 𝓗, H.1 ≤ p) → ∀ (X : VGraph) (induced : Bool),
    (∀ s h : ℤ, HFree.count X 𝓗 induced s h = Local.count X (HFree.pairs X 𝓗 induced) s h) ∧
    Local.LocalOk X p (HFree.pairs X 𝓗 induced)

/-- The problem of cor:connected-H-free for fixed `𝓗`: graph, kind, `(s, h)`. -/
noncomputable def hFreeProblem (𝓗 : HFree.GraphFam) : Problem where
  Inp := VGraph × Bool × ℤ × ℤ
  Out := ℕ
  spec x := HFree.count x.1 𝓗 x.2.1 x.2.2.1 x.2.2.2
  size x := x.1.len + 1 + intBits x.2.2.1 + intBits x.2.2.2

/-- **cor:connected-H-free** (connected sets without small subgraphs). Tier **T** (stated, not to be
proved in this model). **Depends on `TandonHyp`**, and for `p ≥ 3` **on `ThmTandonWidthT`** (through
cor:connected-local); taken as hypotheses.

Paper: "Let `𝓗` be a fixed finite set of simple graphs, each with at most `p` vertices, where `p ≥ 2` is
fixed, and let `G` be a simple graph with `n` vertices and vertex costs. For all integers `s ≥ 1` and
`h`, the number of sets `U ⊆ V(G)` with `|U| = s` and `κ(U) = h` for which `G[U]` is connected and has
no induced subgraph isomorphic to a graph of `𝓗`, and the number of those for which `G[U]` is
connected and has no subgraph isomorphic to a graph of `𝓗`, can be computed in polynomial space and
in time `2^{O(ψ_p(n))}` if `p ≥ 3` and `2^{O(τ̂(n))}` if `p = 2`."

Formal: `TandonHyp M →` for fixed `𝓗`, `p ≥ 2` with every graph of `𝓗` on at most `p` vertices, and
`C ≥ 1`: for `p = 2` the bound `2^{O(τ̂(n))}`, and, if also `ThmTandonWidthT M`, for `p ≥ 3` the bound
`2^{O(ψ_p(n))}`, on the inputs with costs `≤ n^C`, `1 ≤ s ≤ n`, `0 ≤ h ≤ n^{C+1}`.

Deviations: (a) of `CorConnectedHFreeR`; common ones. -/
def CorConnectedHFree (M : TimeModel) : Prop :=
  TandonHyp M → ∀ (𝓗 : HFree.GraphFam) (p : ℕ), 2 ≤ p → (∀ H ∈ 𝓗, H.1 ≤ p) →
    ∀ C : ℕ, 1 ≤ C →
    let F : Set (hFreeProblem 𝓗).Inp := {x | CostsBounded x.1.κ x.1.n C ∧ 1 ≤ x.2.2.1 ∧
      x.2.2.1 ≤ x.1.n ∧ 0 ≤ x.2.2.2 ∧ x.2.2.2 ≤ (x.1.n : ℤ) ^ (C + 1)}
    (p = 2 → M.WithinExp (hFreeProblem 𝓗) F (fun x => tauHat x.1.n)) ∧
      (ThmTandonWidthT M → 3 ≤ p → M.WithinExp (hFreeProblem 𝓗) F (fun x => psi p x.1.n))

/-! ## cor:sigma-rho-dense -/

namespace SRDense

variable (X : VGraph) (D : ℕ)

/-- The variable `x_v = (0, v)`. -/
def xv (v : Fin X.n) : Fin ((D + 1) * X.n) := xq (0 : Fin (D + 1)) v

/-- The threshold bit `z_{v,j+1} = (j+1, v)` (`j : Fin D`). -/
def zv (v : Fin X.n) (j : Fin D) : Fin ((D + 1) * X.n) := xq j.succ v

/-- The disjunction `z_{v,j+1} ∨ ⋁_{w ∈ A} ¬x_w` as a constraint (its indicator). -/
def disj (v : Fin X.n) (j : Fin D) (A : List (Fin X.n)) : BoolConstraint ((D + 1) * X.n) ℚ :=
  bcOf (insert (zv X D v j) (A.map (xv X D)).toFinset) fun B =>
    if B (zv X D v j) || A.any (fun w => !B (xv X D w)) then 1 else 0

/-- The disjunctions of all vertices `v`, all `j ∈ [D]` and all sets `A ⊆ N_G(v)` with `|A| = j` (as
sublists of the increasing list of neighbours): the set `𝒞_k`, `k = D + 1`. -/
def disjs : List (BoolConstraint ((D + 1) * X.n) ℚ) :=
  (List.finRange X.n).flatMap fun v => (List.finRange D).flatMap fun j : Fin D =>
    ((SigmaRho.nbrs X v).sublistsLen (j.val + 1)).map (disj X D v j)

/-- `γ^b_v(a)`: `γ^1_v(a) = 1[a ∈ σ_v] j₂^a`, `γ^0_v(a) = 1[a ∈ ρ_v]` for `a ≤ D`, and `0` for
`a = D + 1`. -/
def gam (σ ρ : Fin X.n → Finset ℕ) (j2 : ℚ) (v : Fin X.n) (b : Bool) (a : ℕ) : ℚ :=
  if a ≤ D then (if b then (if a ∈ σ v then j2 ^ a else 0) else (if a ∈ ρ v then 1 else 0)) else 0

/-- The constraint `g_v` on `x_v, z_{v,1}, …, z_{v,D}`: value `γ^b_v(a) - γ^b_v(a+1)` if `x_v = b`,
`z_{v,j} = 1` for `j ≤ a` and `z_{v,j} = 0` for `j > a`, for some `a ∈ {0, …, D}`, and `0` otherwise. -/
def gv (σ ρ : Fin X.n → Finset ℕ) (j2 : ℚ) (v : Fin X.n) : BoolConstraint ((D + 1) * X.n) ℚ :=
  bcOf (insert (xv X D v) (Finset.univ.image (zv X D v))) fun B =>
    if ∀ j : Fin D, (B (zv X D v j) = true ↔
        (j : ℕ) < ((List.finRange D).takeWhile fun j => B (zv X D v j)).length) then
      gam X D σ ρ j2 v (B (xv X D v)) ((List.finRange D).takeWhile fun j => B (zv X D v j)).length -
        gam X D σ ρ j2 v (B (xv X D v))
          (((List.finRange D).takeWhile fun j => B (zv X D v j)).length + 1)
    else 0

/-- **The instance of the proof of cor:sigma-rho-dense** for `j₂`: variables `x_v` and the threshold
bits, the constraints `g_v` (counted in `L`), the disjunctions as `𝒞_{D+1}`, no clauses, the graph
`G` with the variables `x_v`, `V = V(G)`, `θ = 1`, `𝓕 = ∅`, the costs. -/
def data (σ ρ : Fin X.n → Finset ℕ) (j2 : ℕ) : VEData 1 :=
  ⟨⟨{ I := ⟨(D + 1) * X.n, (List.finRange X.n).map (gv X D σ ρ j2)⟩
      clauses := []
      nv := fun _ => X.n
      G := fun _ => X.G
      dec := fun _ => X.dec
      var := fun _ v => xv X D v }, disjs X D⟩,
    X.n, xv X D, true, [], X.κ⟩

/-- `d^D_U(v) = min{|N_G(v) ∩ U|, D}`. -/
def dD (U : Finset (Fin X.n)) (v : Fin X.n) : ℕ := min (X.nbhd v ∩ U).card D

open Classical in
/-- The number of sets `U` with `|U| = s`, `κ(U) = h`, `Σ_{v ∈ U} d^D_U(v) = i`, `G[U]` connected,
`d^D_U(v) ∈ σ_v` for `v ∈ U` and `d^D_U(v) ∈ ρ_v` for `v ∉ U`. -/
noncomputable def count (σ ρ : Fin X.n → Finset ℕ) (s h : ℤ) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin X.n) =>
    (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧ ∑ v ∈ U, dD X D U v = i ∧ X.Conn U ∧
      (∀ v ∈ U, dD X D U v ∈ σ v) ∧ ∀ v ∉ U, dD X D U v ∈ ρ v).card

end SRDense

/-- **cor:sigma-rho-dense**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof (technical-report version; journal table `tab:enc-connected`): "Let `j₂ ∈ [Dn+1]`. …
take Boolean threshold bits `z_{v,1}, …, z_{v,D}` … For every vertex `v`, every `j ∈ [D]` and every set
`A ⊆ N_G(v)` with `|A| = j`, add the constraint … that is the indicator of the disjunction
`z_{v,j} ∨ ⋁_{w∈A} ¬x_w`. … add a constraint `g_v` … So the number is the coefficient of `j₂^i` in
`Φ_𝓘(s,h,1)`, a polynomial in `j₂` of degree at most `Dn` … The disjunctions are at most `Dn^{D+1}` in
number, each on at most `D+1` variables, with values in `{0,1}`; the constraints `g_v` have `D+1`
variables each and total width `(D+1)n`; the instance has `(D+1)n` variables and an encoding of
length `n^{O(1)}`, so `S = (2D+3)n`. For `D ≥ 2`, (ii) with `k = D+1`, the disjunctions as `𝒞_k` and
`B = D+1` gives the bound. For `D = 1`, every disjunction `z_{v,1} ∨ ¬x_w` is a clause, and the first
bound of (i) applies."

Formal: for fixed `D ≥ 1` and `C ≥ 1` there is `c` such that for every graph with costs `≤ n^C` and
all `σ_v, ρ_v`: the count is `Σ_{j₂ ∈ [Dn+1]} ν_{i,j₂} Φ_{j₂}(s, h, 1)` (degree bound `Dn`) for
`s ≥ 1`; for `j₂ ∈ [Dn+1]` the instance has `S = (2D+3)n`, its `𝒞_{D+1}` is `0/1`-valued of arity
`≤ D+1`, and (for `n ≥ 1`) it satisfies the hypotheses of (i)/(ii) with `B = D+1`.

Deviations. (a) For `D = 1` the disjunctions stay in `𝒞_2` (the paper makes them clauses); the `k = 2`
route of lem:vertex-encoding (`VEData.k2`, part of the proved `LemVertexEncodingR`) turns them into
clauses. (b) The identity is stated for all `σ_v, ρ_v ⊆ ℕ`. -/
def CorSigmaRhoDenseR : Prop :=
  ∀ D C : ℕ, 1 ≤ D → 1 ≤ C → ∃ c : ℕ, ∀ (X : VGraph) (σ ρ : Fin X.n → Finset ℕ),
    CostsBounded X.κ X.n C →
    (∀ (s h : ℤ) (i : ℕ), 1 ≤ s →
      (SRDense.count X D σ ρ s h i : ℚ) =
        ∑ j2 ∈ Finset.Icc 1 (D * X.n + 1),
          nu (D * X.n) i j2 * (SRDense.data X D σ ρ j2).Phi s h (fun _ => 1)) ∧
    ∀ j2 : ℕ, 1 ≤ j2 → j2 ≤ D * X.n + 1 →
      (SRDense.data X D σ ρ j2).S = (2 * D + 3) * X.n ∧
      (SRDense.data X D σ ρ j2).Dk.ZeroOne (D + 1) ∧
      (1 ≤ X.n → VEOk (D + 1) C c (SRDense.data X D σ ρ j2))

/-- The problem of cor:sigma-rho-dense for fixed `D`: graph, `σ`, `ρ`, `(s, h, i)`. -/
noncomputable def srDenseProblem (D : ℕ) : Problem where
  Inp := Σ X : VGraph, (Fin X.n → Finset ℕ) × (Fin X.n → Finset ℕ) × ℤ × ℤ × ℕ
  Out := ℕ
  spec x := SRDense.count x.1 D x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  size x := x.1.len + setsLen x.2.1 + setsLen x.2.2.1 + intBits x.2.2.2.1 + intBits x.2.2.2.2.1 +
    Nat.size x.2.2.2.2.2

/-- **cor:sigma-rho-dense** (connected `(σ,ρ)`-sets on dense graphs). Tier **T** (stated, not to be
proved in this model). **Depends on `TandonHyp`**, and for `D ≥ 2` **on `ThmTandonWidthT`** (through
lem:vertex-encoding (ii) with `k = D+1 ≥ 3`); taken as hypotheses.

Paper: "Let `D ≥ 1` be fixed, let `G` be a simple graph with `n` vertices and vertex costs, and for every
vertex `v` let `σ_v, ρ_v ⊆ {0, …, D}`. For all integers `s ≥ 1`, `h` and `i`, the number of sets
`U ⊆ V(G)` with `|U| = s`, `κ(U) = h` and `Σ_{v∈U} d^D_U(v) = i` such that `G[U]` is connected,
`d^D_U(v) ∈ σ_v` for every `v ∈ U` and `d^D_U(v) ∈ ρ_v` for every `v ∉ U` can be computed in polynomial
space and in time `2^{O(ψ_{D+1}(n))}` if `D ≥ 2`, and in time `2^{O(τ̂(n))}` if `D = 1`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`: for `D = 1` the bound `2^{O(τ̂(n))}`, and, if also
`ThmTandonWidthT M`, for fixed `D ≥ 2` the bound `2^{O(ψ_{D+1}(n))}`, on the inputs with costs `≤ n^C`,
`σ_v, ρ_v ⊆ {0, …, D}`, `1 ≤ s ≤ n`, `0 ≤ h ≤ n^{C+1}`, `i ≤ Dn`.

Deviations: common ones. -/
def CorSigmaRhoDense (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    let F : (D : ℕ) → Set (srDenseProblem D).Inp := fun D => {x | CostsBounded x.1.κ x.1.n C ∧
      (∀ v, x.2.1 v ⊆ Finset.range (D + 1) ∧ x.2.2.1 v ⊆ Finset.range (D + 1)) ∧
      1 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ x.1.n ∧ 0 ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 ≤ (x.1.n : ℤ) ^ (C + 1) ∧
      x.2.2.2.2.2 ≤ D * x.1.n}
    M.WithinExp (srDenseProblem 1) (F 1) (fun x => tauHat x.1.n) ∧
      (ThmTandonWidthT M → ∀ D : ℕ, 2 ≤ D →
        M.WithinExp (srDenseProblem D) (F D) (fun x => psi (D + 1) x.1.n))

end PaperII.Batch3
