/-
Paper II (`../paper/main.tex`, statements unchanged since; proofs read
at): draft statements of batch 4 (sections `sec:orders` and `sec:directed`,
environments 25 to 30 and 34 to 41 of DESIGN.md §4).

Statements only (`def … : Prop`) and the constructions they mention; no proofs. Tiers as in
`../../DESIGN.md` §2.4 and batches 1 to 3:
* **M** pure mathematics, stated exactly;
* **R** reduction correctness: the paper's construction (the instance that the proof in the
  technical-report version builds; the journal's tables `tab:enc-orders` and `tab:enc-directed`
  summarise the same instances) is defined explicitly, never existentially, and the statement asserts
  the identity "paper's quantity = post-processing of the partition functions (or of `P_Π`) of the
  instances", the hypotheses of the called result for every instance and the parameters the proof
  uses. The R statements are stated so that they combine with the proved `Batch2.ThmOrderCspR`
  (`thmOrderCspR`), `Batch1.LemPolynomialValuesR`, `Batch2.ThmDirectedR` (`thmDirectedR`) or
  directly with `thm:tandon` (`TandonHyp`, through `OrderInst.canon`);
* **T** running time against an abstract `TimeModel` (stated and frozen, not to be proved until a
  machine model instantiates `TimeModel`).

Environments of batch 4 and their statements.

| Label | Statements | Tier | Called result (R) | Hypotheses of the T statement |
|---|---|---|---|---|
| cor:fas | `CorFasR`, `CorFas` | R, T | thm:order-csp | `TandonHyp` |
| cor:successive-orderings | `CorSuccessiveOrderingsR`, `CorSuccessiveOrderings` | R, T | thm:order-csp | `TandonHyp` |
| cor:partitions | `CorPartitionsR`, `CorPartitions` | R, T | thm:order-csp (i); lem:polynomial-values (ii)-(iv) | `TandonHyp` |
| cor:all-multicuts | `CorAllMulticutsR`, `CorAllMulticuts` | R, T | lem:polynomial-values | `TandonHyp` |
| cor:multicuts | `CorMulticutsR`, `CorMulticuts` | R, T | cor:all-multicuts | `TandonHyp` |
| cor:edge-multiway-cuts | `CorEdgeMultiwayCutsR`, `CorEdgeMultiwayCuts` | R, T | cor:all-multicuts | `TandonHyp` |
| cor:dfvs | `CorDfvsR`, `CorDfvs` | R, T | lem:size-cost + thm:directed (i) | `TandonHyp` |
| thm:strong-sets | `ThmStrongSetsR`, `ThmStrongSets` | R, T | lem:size-cost + thm:directed (iii), (ii) | `TandonHyp` |
| cor:rooted-sets | `CorRootedSetsR`, `CorRootedSets` | R, T | lem:size-cost + thm:directed (iv) | `TandonHyp` |
| cor:directed-counts | `CorDirectedCountsR`, `CorDirectedCountsIIIR`, `CorDirectedCounts` | R, R, T | lem:size-cost + thm:directed (v), (i) | `TandonHyp` |
| cor:directed-colourings | `CorDirectedColouringsR`, `CorDirectedColourings` | R, T | thm:tandon | `TandonHyp` |
| cor:directed-multiway-cuts | `CorDirectedMultiwayCutsR`, `CorDirectedMultiwayCutsExpM`, `CorDirectedMultiwayCuts` | R, M, T | lem:size-cost + thm:directed (v) | `TandonHyp` |
| cor:modes | `CorModesR`, `CorModes` | R, T | lem:size-cost + thm:directed (i) (and its instances for (b)) | `TandonHyp` |
| thm:arc-sets | `ThmArcSetsR`, `ThmArcSets` | R, T | lem:size-cost + thm:directed | `TandonHyp` |

No statement of this batch uses `thm:tandon-width`: the bound of the remark after cor:modes (through
cor:directed-width) is not part of the corollary and is not stated.

**lem:size-cost with thm:directed.** The directed counts by size and cost (`|Y| = s`, `κ(Y) = h`) are
read off the polynomials `P_Π` of the instances `𝓘[j,j']` of lem:size-cost: `scDir` adds the
constraints of lem:size-cost (value `j j'^{κ}` at `θ`, `1` otherwise, on the variables of `W`) to data
of thm:directed, and `scSum N C s h F Π = Σ_{j ∈ [N+1]} Σ_{j' ∈ [N^{C+1}+1]} γ^{s,h}_{j,j'} P_Π(F j j')`
with the explicit `Batch1.gamma` of `LemSizeCostI`. Each R statement asserts the identity for all
integers `s, h` and that every `F j j'` in the range of lem:size-cost satisfies the hypotheses of
`ThmDirectedR` (`DirOk B c`: arity and encoding `≤ S^c`), with the paper's bound on `S`.

Deviations common to all statements of this file (each docstring lists its own).
1. Space bounds ("polynomial space") are out of scope (DESIGN.md §2.6).
2. `O(·)` is read with constants chosen after the fixed parameters (`B`, `C`, `k`, `c₀`) and the
   encoding exponents (DESIGN.md §2.2); `2^{O(E)}` time is `TimeModel.WithinExp` (`2^{K(E+1)}`).
3. Costs are natural numbers bounded by `n^C` for a fixed `C` (paper, Preliminaries, "Costs"; for
   cor:modes `N^C`, as stated there); cor:multicuts also requires `κ_e ≥ 1`, as stated there.
4. Sets of pairs, terminals and precedences are lists without repetitions (the T families and,
   where the encoding bound needs it, the R statements require `Nodup`); the order of a list of
   terminals fixes the chain of comparisons or the numbering `t_0, …, t_{p-1}`.
5. Integer indices: `s, h` are integers (`ℤ`) where lem:size-cost is used (as in `Batch1.gamma`);
   costs and indices read as coefficients of `z^h`, `q^c`, `y^c`, `w^s`, `s^j` are natural numbers (for
   negative values the counts are `0`). In T statements every index is restricted to the range where
   the count can be nonzero (the count is 0 outside this range).
6. Linear orders are bijections `π : Fin n → Fin n` (`π v` the position of `v`); partitions are
   Mathlib `Finpartition`s of `Fin n` (nonempty blocks).
7. The roots `r` of thm:directed are universally quantified in the R statements whose property does
   not use them (the construction is the same for every `r`); `n ≥ 1` wherever thm:directed is called
   (it needs `n_H ≥ 1`), which the paper's statements either assume or leave trivial.
8. Graphs built by a construction (copies, subdivisions, merged parallel arcs, the precedence graph)
   are `Digraph.mk'` of a Boolean adjacency, hence decidable; input graphs carry decidable adjacency.
9. Finite inputs (DESIGN.md §2.3): every input of a T statement is a value of a concrete finitary
   type (numbers, `Fin n`, lists, finsets, decidable graphs, Boolean constraints as tables). The
   constructed `OrderInst`s are not canonical; the composition with `TandonHyp` goes through
   `OrderInst.canon` (same encoding, class and `Z`), as for `ThmDirectedR`.
-/
import PaperII.Spec.Batch3

namespace PaperII.Batch4

open RingCSPSpec PaperII.Batch1 PaperII.Batch2 PaperII.Batch3
open scoped Polynomial

/-! ## Common definitions -/

/-- `z^k ∈ ℚ[z]`. -/
noncomputable def zpow (k : ℕ) : ℚ[X] := Polynomial.X ^ k

/-- The strict comparison `a(u) < a(v)`. -/
def ltC {n : ℕ} (u v : Fin n) : Comparison n := ⟨u, v, true⟩

/-- The comparisons `a(u_1) < a(u_2) < ⋯ < a(u_p)` of a list (consecutive entries). -/
def chainC {n : ℕ} (us : List (Fin n)) : List (Comparison n) :=
  (us.zip us.tail).map fun p => ltC p.1 p.2

/-- The *pair constraint* on `u, u'`: value `1` if `a(u) ≠ a(u')`, `0` otherwise (for `u = u'` it is
the constant `0`). -/
def pairC {n : ℕ} {R : Type} [Zero R] [One R] (u u' : Fin n) : OrderConstraint n R :=
  ocOfLt {u, u'} fun lt => if eqOn lt u u' then 0 else 1

/-- The neighbours of `v` in a simple graph, in increasing order. -/
def nbrs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun u => G.Adj v u

/-- Two vertices lie in one block of a partition of `Fin n`. -/
def SameBlock {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (u v : Fin n) : Prop :=
  ∃ p ∈ P.parts, u ∈ p ∧ v ∈ p

/-- The *least-cost reading* of a polynomial `Z ∈ ℚ[z]` against a set `K ⊆ ℕ` of costs of feasible
objects: `Z ≠ 0` exactly if there is a feasible object, and then the lowest power of `z` with a
nonzero coefficient is the least feasible cost. -/
def LeastRead (Z : ℚ[X]) (K : Set ℕ) : Prop :=
  (Z ≠ 0 ↔ K.Nonempty) ∧ (K.Nonempty → IsLeast K Z.natTrailingDegree)

/-! ## cor:fas -/

/-- The data of cor:fas: a directed graph `H` on `Fin n` (loops allowed, no parallel arcs: a
`Digraph`), arc costs `κ u v` (read on the arcs) and the list `P` of pairs. -/
structure FasData where
  /-- Number of vertices. -/
  n : ℕ
  /-- The directed graph. -/
  H : Digraph (Fin n)
  /-- Decidable adjacency (`H` is an input). -/
  dec : DecidableRel H.Adj
  /-- Arc costs (the cost of the arc `(u, v)` is `κ u v`). -/
  κ : Fin n → Fin n → ℕ
  /-- The pairs `P`. -/
  P : List (Fin n × Fin n)

attribute [instance] FasData.dec

namespace FasData

variable (A : FasData)

/-- The arcs (loops included). -/
def arcs : List (Fin A.n × Fin A.n) := arcList A.H

/-- `m`, the number of arcs. -/
def m : ℕ := A.arcs.length

/-- Arc costs in `{0, …, n^C}`. -/
def CostsOk (C : ℕ) : Prop := ∀ e ∈ A.arcs, A.κ e.1 e.2 ≤ A.n ^ C

/-- The total cost of the backward arcs of the order `π` (the arc `(u, v)` goes backwards if `v`
does not come after `u`; a loop always goes backwards). -/
def backCost (π : Fin A.n → Fin A.n) : ℕ :=
  ((A.arcs.filter fun e => decide (π e.2 ≤ π e.1)).map fun e => A.κ e.1 e.2).sum

open Classical in
/-- The number of linear orders `π` (bijections `V → {0, …, n-1}`) in which `u` comes before `u'`
for every `(u, u') ∈ P` and the backward arcs have total cost `h`. -/
noncomputable def count (h : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Fin A.n → Fin A.n =>
    Function.Bijective π ∧ (∀ p ∈ A.P, π p.1 < π p.2) ∧ A.backCost π = h).card

/-- **The data of the proof of cor:fas** for thm:order-csp: `V = V(H)`, the comparisons
`a(u) < a(u')` for `(u, u') ∈ P`, and for every arc `(u, v)` the constraint on `a(u), a(v)` with value
`z^{κ_e}` if `a(u) ≥ a(v)` and `1` otherwise. -/
noncomputable def data : OrderCspData :=
  ⟨A.n, A.P.map fun p => ltC p.1 p.2,
    A.arcs.map fun e => ocOfLt {e.1, e.2} fun lt => if lt e.1 e.2 then 1 else zpow (A.κ e.1 e.2)⟩

/-- A binary encoding length: `n`, the adjacency matrix, the costs of the arcs, the pairs. -/
def len : ℕ :=
  A.n + 1 + A.n ^ 2 + (A.arcs.map fun e => Nat.size (A.κ e.1 e.2) + 1).sum +
    A.P.length * (2 * Nat.size A.n + 2)

end FasData

/-- **cor:fas**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "Apply thm:order-csp with `V = V(H)`, `j = n`, the comparisons `a(u) < a(u')` for
`(u,u') ∈ P`, and for every arc `e` from `u` to `v` the constraint on `a(u)` and `a(v)` with value
`z^{κ_e}` if `a(u) ≥ a(v)` and `1` otherwise. Then `r = m ≤ n²`, `|ℋ| = |P|`, and the coefficient of
`z^h` is the count."

Formal: for fixed `C ≥ 1` there is `c` such that for every `H` with arc costs `≤ n^C` and every list
`P` without repetitions: the count is the coefficient of `z^h` in `surjSum n` of `FasData.data`; the
data satisfy the hypotheses of `ThmOrderCspR` (scopes `≤ 2`, degree bound `n^C` on the box, encoding
`≤ (n+1)^c` for `n ≥ 1`), with `|V| = n`, `r = m ≤ n²`, `|ℋ| = |P|`.

Deviations. (a) `P` has no repetitions (a set, as in the paper); with repetitions the encoding is
not bounded in `n`. (b) Encoding bound `(n+1)^c` rather than `n^c`: at `n = 1` a loop gives
encoding length `≥ 2 > 1^c` (`Proofs/Batch4Counter.lean`); `(n+1)^c ≤ n^{2c}` for `n ≥ 2`. -/
def CorFasR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ A : FasData, A.CostsOk C → A.P.Nodup →
    (∀ h : ℕ, (A.count h : ℚ) = (A.data.surjSum A.n).coeff h) ∧
    (∀ g ∈ A.data.C, g.scope.card ≤ 2) ∧
    OrderInst.DegBound (A.data.n ^ C) (A.data.boxInst A.data.n) ∧
    (1 ≤ A.n → A.data.encLen ≤ (A.data.n + 1) ^ c) ∧
    A.data.n = A.n ∧ A.data.C.length = A.m ∧ A.data.H.length = A.P.length ∧ A.m ≤ A.n ^ 2

/-- The problem of cor:fas: given `(H, κ, P)` and `h` (in binary), output the count. -/
noncomputable def fasProblem : Problem where
  Inp := FasData × ℕ
  Out := ℕ
  spec x := x.1.count x.2
  size x := x.1.len + Nat.size x.2

/-- **cor:fas** (feedback arc sets). Tier **T** (stated, not to be proved in this model). **Depends
on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `H` be a directed graph with `n` vertices, `m` arcs, no parallel arcs and arc costs, and
let `P` be a set of pairs of vertices. For every integer `h`, the number of linear orders of `V(H)`
in which `u` comes before `u'` for every pair `(u,u') ∈ P` and the backward arcs have total cost `h`
can be computed in polynomial space, in time `2^{O(τ̂(n+m))}` and in time `2^{O(τ(n+m+|P|))}`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, both bounds for `fasProblem` on the inputs with arc costs
`≤ n^C`, `P` without repetitions and `h ≤ m n^C`.

Deviations. (a) Space out of scope. (b) `h` is restricted to the range `0 ≤ h ≤ m n^C` where the
count can be nonzero (negative `h` is not representable; the count is `0` outside this range).
(c) Costs in `{0, …, n^C}` (paper, Preliminaries). (d) Finite inputs: the cost table is `0` off the
arcs (those values are never read and are not in `len`). -/
def CorFas (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    let F : Set fasProblem.Inp :=
      {x | x.1.CostsOk C ∧ (∀ u v, ¬ x.1.H.Adj u v → x.1.κ u v = 0) ∧ x.1.P.Nodup ∧
        x.2 ≤ x.1.m * x.1.n ^ C}
    M.WithinExp fasProblem F (fun x => tauHat (x.1.n + x.1.m)) ∧
    M.WithinExp fasProblem F (fun x => tau (x.1.n + x.1.m + x.1.P.length))

/-! ## cor:successive-orderings -/

/-- A simple graph on `Fin n` with decidable adjacency. -/
structure SGraph where
  /-- Number of vertices. -/
  n : ℕ
  /-- The graph. -/
  G : SimpleGraph (Fin n)
  /-- Decidable adjacency (graphs are inputs). -/
  dec : DecidableRel G.Adj

attribute [instance] SGraph.dec

namespace SGraph

variable (X : SGraph)

/-- A binary encoding length: `n` and the adjacency matrix. -/
def len : ℕ := X.n + 1 + X.n ^ 2

/-- `v` is *bad* in the order `π`: it is not the first and comes before all its neighbours. -/
def Bad (π : Fin X.n → Fin X.n) (v : Fin X.n) : Prop :=
  (π v : ℕ) ≠ 0 ∧ ∀ u, X.G.Adj v u → π v < π u

open Classical in
/-- The number of linear orders with exactly `k` bad vertices and, if `f = some f₀`, first vertex
`f₀`. -/
noncomputable def badCount (k : ℕ) (f : Option (Fin X.n)) : ℕ :=
  (Finset.univ.filter fun π : Fin X.n → Fin X.n =>
    Function.Bijective π ∧ (∀ f₀ ∈ f, (π f₀ : ℕ) = 0) ∧
      (Finset.univ.filter fun v => X.Bad π v).card = k).card

/-- `π` is an st-numbering: first vertex `s`, last vertex `t`, and every other vertex has a
neighbour before it and a neighbour after it. -/
def StNum (s t : Fin X.n) (π : Fin X.n → Fin X.n) : Prop :=
  Function.Bijective π ∧ (π s : ℕ) = 0 ∧ (π t : ℕ) = X.n - 1 ∧
    ∀ v, v ≠ s → v ≠ t → (∃ u, X.G.Adj v u ∧ π u < π v) ∧ ∃ u, X.G.Adj v u ∧ π v < π u

open Classical in
/-- The number of st-numberings. -/
noncomputable def stCount (s t : Fin X.n) : ℕ :=
  (Finset.univ.filter fun π : Fin X.n → Fin X.n => X.StNum s t π).card

end SGraph

namespace Succ

variable (X : SGraph)

/-- `a_v` (index `v`) among the `2n + 1` variables of (i). -/
def ia (v : Fin X.n) : Fin (2 * X.n + 1) := ⟨v, by omega⟩
/-- `c_v` (index `n + v`). -/
def ic (v : Fin X.n) : Fin (2 * X.n + 1) := ⟨X.n + v, by omega⟩
/-- `⊥` (index `2n`). -/
def ibot : Fin (2 * X.n + 1) := ⟨2 * X.n, by omega⟩

/-- **The data of the proof of cor:successive-orderings (i)**: variables `a_v`, `c_v`, `⊥`; the
comparisons `⊥ < a_v`, `c_v < a_u` for `u ∈ N_G(v)` and, for a first vertex `f`, `a_f < a_w` for
`w ≠ f`; for every `v` the constraint `g_v` on `c_v, a_v, ⊥` with value `1` if `c_v = ⊥`, `z - 1` if
`c_v = a_v ≠ ⊥`, and `0` otherwise. -/
noncomputable def data1 (f : Option (Fin X.n)) : OrderCspData :=
  ⟨2 * X.n + 1,
    (List.finRange X.n).map (fun v => ltC (ibot X) (ia X v)) ++
      (List.finRange X.n).flatMap (fun v => (nbrs X.G v).map fun u => ltC (ic X v) (ia X u)) ++
      (match f with
        | none => []
        | some f₀ => ((List.finRange X.n).filter (· ≠ f₀)).map fun w => ltC (ia X f₀) (ia X w)),
    (List.finRange X.n).map fun v =>
      ocOfLt {ic X v, ia X v, ibot X} fun lt =>
        if eqOn lt (ic X v) (ibot X) then 1
        else if eqOn lt (ic X v) (ia X v) && !eqOn lt (ia X v) (ibot X) then Polynomial.X - 1
        else 0⟩

/-- The vertices other than `s` and `t`. -/
def others (s t : Fin X.n) : Finset (Fin X.n) := Finset.univ.filter fun v => v ≠ s ∧ v ≠ t

/-- Their increasing enumeration. -/
noncomputable def oth (s t : Fin X.n) : Fin (others X s t).card ≃o {v // v ∈ others X s t} :=
  (others X s t).orderIsoOfFin rfl

/-- Number of variables of (ii): `a_v` (`n`), `c_v, d_v` for `v ∉ {s, t}`, `⊥`, `⊤`. -/
def nW (s t : Fin X.n) : ℕ := X.n + 2 * (others X s t).card + 2

section st
variable (s t : Fin X.n)
/-- `a_v`. -/
def ja (v : Fin X.n) : Fin (nW X s t) := ⟨v, by unfold nW; omega⟩
/-- `c_v` for the `k`-th vertex of `others`. -/
def jc (k : Fin (others X s t).card) : Fin (nW X s t) := ⟨X.n + k, by unfold nW; omega⟩
/-- `d_v` for the `k`-th vertex of `others`. -/
def jd (k : Fin (others X s t).card) : Fin (nW X s t) :=
  ⟨X.n + (others X s t).card + k, by unfold nW; omega⟩
/-- `⊥`. -/
def jbot : Fin (nW X s t) := ⟨X.n + 2 * (others X s t).card, by unfold nW; omega⟩
/-- `⊤`. -/
def jtop : Fin (nW X s t) := ⟨X.n + 2 * (others X s t).card + 1, by unfold nW; omega⟩
end st

/-- **The data of the proof of cor:successive-orderings (ii)**: variables `a_v`, `c_v, d_v`
(`v ∉ {s, t}`), `⊥, ⊤` (`3n - 2` in all for `s ≠ t`); comparisons `⊥ < a_v < ⊤`, `a_s < a_w` for
`w ≠ s`, `a_w < a_t` for `w ≠ t`, `c_v < a_u` and `a_u < d_v` for `v ∉ {s,t}` and `u ∈ N_G(v)`; for
`v ∉ {s,t}` a constraint on `c_v, a_v, ⊥` with value `1` if `c_v = ⊥`, `-1` if `c_v = a_v ≠ ⊥`, `0`
otherwise, and one on `d_v, a_v, ⊤` with value `1` if `d_v = ⊤`, `-1` if `d_v = a_v ≠ ⊤`, `0`
otherwise. -/
noncomputable def data2 (s t : Fin X.n) : OrderCspData :=
  let K := (others X s t).card
  let v : Fin K → Fin X.n := fun k => (oth X s t k).1
  ⟨nW X s t,
    (List.finRange X.n).flatMap (fun w =>
        [ltC (jbot X s t) (ja X s t w), ltC (ja X s t w) (jtop X s t)]) ++
      ((List.finRange X.n).filter (· ≠ s)).map (fun w => ltC (ja X s t s) (ja X s t w)) ++
      ((List.finRange X.n).filter (· ≠ t)).map (fun w => ltC (ja X s t w) (ja X s t t)) ++
      (List.finRange K).flatMap (fun k => (nbrs X.G (v k)).flatMap fun u =>
        [ltC (jc X s t k) (ja X s t u), ltC (ja X s t u) (jd X s t k)]),
    (List.finRange K).flatMap fun k =>
      [ocOfLt {jc X s t k, ja X s t (v k), jbot X s t} fun lt =>
          if eqOn lt (jc X s t k) (jbot X s t) then 1
          else if eqOn lt (jc X s t k) (ja X s t (v k)) && !eqOn lt (ja X s t (v k)) (jbot X s t)
          then -1 else 0,
        ocOfLt {jd X s t k, ja X s t (v k), jtop X s t} fun lt =>
          if eqOn lt (jd X s t k) (jtop X s t) then 1
          else if eqOn lt (jd X s t k) (ja X s t (v k)) && !eqOn lt (ja X s t (v k)) (jtop X s t)
          then -1 else 0]⟩

end Succ

/-- **cor:successive-orderings**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof (technical report; journal table `tab:enc-orders`): (i) with the data `Succ.data1`
(`2n + 1` variables), thm:order-csp with `j = n + 1` and `r = n`; an order `π` contributes
`z^{1 + #bad}`, so the count is the coefficient of `z^{k+1}`; for a first vertex `f`, the comparisons
`a_f < a_w` are added. (ii) with `Succ.data2` (`3n - 2` variables), `j = n + 2`, `r = 2n - 4`; an
order from `s` to `t` contributes `1` exactly if it is an st-numbering, and other surjections
contribute `0`.

Formal: there is `c` such that: (i) for `n ≥ 1`, all `k` and `f`, the count is the coefficient of
`z^{k+1}` in `surjSum (n+1)` of `data1 f`, and `data1 f` satisfies the hypotheses of `ThmOrderCspR`
with `B = 3`, `C = 1` (scopes `≤ 3`, degree `≤ 1`, encoding `≤ (2n+1)^c`), `2n + 1` variables,
`r = n`; (ii) for `s ≠ t`, the number of st-numberings is the constant coefficient
of `surjSum (n+2)` of `data2 s t`, which satisfies the hypotheses of `ThmOrderCspR` with `B = 3`,
`C = 1`, `3n - 2` variables, `r = 2n - 4`, `n + 2 ≤ 3n - 2`.

Deviations. (a) In (i) `n ≥ 1` (for `n = 0` the empty order has no first vertex and the reading
`z^{k+1}` fails; the count is trivial). -/
def CorSuccessiveOrderingsR : Prop :=
  ∃ c : ℕ, ∀ X : SGraph,
    (1 ≤ X.n → ∀ (f : Option (Fin X.n)),
      (∀ k : ℕ, (X.badCount k f : ℚ) = ((Succ.data1 X f).surjSum (X.n + 1)).coeff (k + 1)) ∧
      (∀ g ∈ (Succ.data1 X f).C, g.scope.card ≤ 3) ∧
      OrderInst.DegBound ((Succ.data1 X f).n ^ 1) ((Succ.data1 X f).boxInst (Succ.data1 X f).n) ∧
      (Succ.data1 X f).encLen ≤ (Succ.data1 X f).n ^ c ∧
      (Succ.data1 X f).n = 2 * X.n + 1 ∧ (Succ.data1 X f).C.length = X.n) ∧
    (∀ s t : Fin X.n, s ≠ t →
      ((X.stCount s t : ℚ) = ((Succ.data2 X s t).surjSum (X.n + 2)).coeff 0) ∧
      (∀ g ∈ (Succ.data2 X s t).C, g.scope.card ≤ 3) ∧
      OrderInst.DegBound ((Succ.data2 X s t).n ^ 1)
        ((Succ.data2 X s t).boxInst (Succ.data2 X s t).n) ∧
      (Succ.data2 X s t).encLen ≤ (Succ.data2 X s t).n ^ c ∧
      (Succ.data2 X s t).n = 3 * X.n - 2 ∧ (Succ.data2 X s t).C.length = 2 * X.n - 4 ∧
      X.n + 2 ≤ 3 * X.n - 2)

/-- The problem of cor:successive-orderings (i): graph, `k` (in binary), optional first vertex. -/
noncomputable def badProblem : Problem where
  Inp := Σ X : SGraph, ℕ × Option (Fin X.n)
  Out := ℕ
  spec x := x.1.badCount x.2.1 x.2.2
  size x := x.1.len + Nat.size x.2.1 + Nat.size x.1.n + 1

/-- The problem of cor:successive-orderings (ii): graph and distinct `s, t`. -/
noncomputable def stProblem : Problem where
  Inp := Σ X : SGraph, Fin X.n × Fin X.n
  Out := ℕ
  spec x := x.1.stCount x.2.1 x.2.2
  size x := x.1.len + 2 * Nat.size x.1.n

/-- **cor:successive-orderings**. Tier **T** (stated, not to be proved in this model). **Depends on
`TandonHyp`** (taken as a hypothesis).

Paper: "Let `G` be a simple graph with `n` vertices. (i) For every integer `k`, the number of linear
orders of `V(G)` with exactly `k` bad vertices, and the number of those with a given first vertex,
can be computed in polynomial space and time `2^{O(τ̂(n))}`. (ii) For distinct vertices `s` and `t`,
the number of st-numberings of `G` can be computed in polynomial space and time `2^{O(τ̂(n))}`."

Formal: `TandonHyp M →` the bound `2^{O(τ̂(n))}` for `badProblem` on the inputs with `k ≤ n`, and for
`stProblem` on the inputs with `s ≠ t`.

Deviations. (a) Space out of scope. (b) `k ≤ n` (the range where the count can be nonzero). -/
def CorSuccessiveOrderings (M : TimeModel) : Prop :=
  TandonHyp M →
    M.WithinExp badProblem {x | x.2.1 ≤ x.1.n} (fun x => tauHat x.1.n) ∧
    M.WithinExp stProblem {x | x.2.1 ≠ x.2.2} (fun x => tauHat x.1.n)

/-! ## cor:partitions -/

/-- The data of cor:partitions: a simple graph on `Fin n` with two edge costs `κ^≠_e`, `κ^=_e`
(the costs of the edge `uv`, `u < v`, are `κne u v` and `κeq u v`). -/
structure PGraph where
  /-- Number of vertices. -/
  n : ℕ
  /-- The graph. -/
  G : SimpleGraph (Fin n)
  /-- Decidable adjacency. -/
  dec : DecidableRel G.Adj
  /-- `κ^≠`. -/
  κne : Fin n → Fin n → ℕ
  /-- `κ^=`. -/
  κeq : Fin n → Fin n → ℕ

attribute [instance] PGraph.dec

/-- Partitions of `Fin n` into nonempty blocks. -/
abbrev Part (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))

namespace PGraph

variable (X : PGraph)

/-- The edges `uv`, `u < v`. -/
def edges : List (Fin X.n × Fin X.n) := edgeList X.G

/-- `m`. -/
def m : ℕ := X.edges.length

/-- Costs in `{0, …, n^C}`. -/
def CostsOk (C : ℕ) : Prop := ∀ e ∈ X.edges, X.κne e.1 e.2 ≤ X.n ^ C ∧ X.κeq e.1 e.2 ≤ X.n ^ C

open Classical in
/-- The cost of a partition: `κ^≠_e` for the edges between blocks, `κ^=_e` for the others. -/
noncomputable def cost (P : Part X.n) : ℕ :=
  (X.edges.map fun e => if SameBlock P e.1 e.2 then X.κeq e.1 e.2 else X.κne e.1 e.2).sum

/-- A binary encoding length: `n`, the adjacency matrix, the two costs of every edge. -/
def len : ℕ :=
  X.n + 1 + X.n ^ 2 + (X.edges.map fun e => Nat.size (X.κne e.1 e.2) + Nat.size (X.κeq e.1 e.2) + 2).sum

/-- The edge constraint on the labels `au, av`: `z^{κ^≠}` if `au ≠ av`, `z^{κ^=}` if `au = av`. -/
noncomputable def edgeC {N : ℕ} (au av : Fin N) (e : Fin X.n × Fin X.n) : OrderConstraint N ℚ[X] :=
  ocOfLt {au, av} fun lt => if eqOn lt au av then zpow (X.κeq e.1 e.2) else zpow (X.κne e.1 e.2)

open Classical in
/-- (i): partitions into `j` nonempty blocks of cost `h`. -/
noncomputable def count1 (j h : ℕ) : ℕ :=
  (Finset.univ.filter fun P : Part X.n => P.parts.card = j ∧ X.cost P = h).card

/-- (ii): no two terminals of the list `us` in one block. -/
def SepTerm (us : List (Fin X.n)) (P : Part X.n) : Prop := us.Pairwise fun u u' => ¬ SameBlock P u u'

/-- (iii), (iv): the two vertices of every pair of `D` in different blocks. -/
def SepPairs (D : List (Fin X.n × Fin X.n)) (P : Part X.n) : Prop :=
  ∀ p ∈ D, ¬ SameBlock P p.1 p.2

open Classical in
/-- (iv): partitions into `j` nonempty blocks of cost `h`, each inducing a connected subgraph, that
separate the pairs of `D`. -/
noncomputable def count4 (D : List (Fin X.n × Fin X.n)) (j h : ℕ) : ℕ :=
  (Finset.univ.filter fun P : Part X.n => P.parts.card = j ∧ X.cost P = h ∧
    (∀ p ∈ P.parts, (X.G.induce (p : Set (Fin X.n))).Connected) ∧ X.SepPairs D P).card

/-- **The data of the proof of (i)** for thm:order-csp: a label `a_v` per vertex, `ℋ = ∅`, the edge
constraints. -/
noncomputable def data1 : OrderCspData := ⟨X.n, [], X.edges.map fun e => X.edgeC e.1 e.2 e⟩

/-- **The instance of the proof of (ii)** for lem:polynomial-values: labels with domain
`{0, …, n-1}`, the comparisons `a_{u_i} < a_{u_{i+1}}` and the edge constraints. -/
noncomputable def inst2 (us : List (Fin X.n)) : OrderInst ℚ[X] :=
  ⟨X.n, fun _ => 0, fun _ => X.n - 1, chainC us, X.edges.map fun e => X.edgeC e.1 e.2 e⟩

/-- **The instance of the proof of (iii)**: labels with domain `{0, …, n-1}`, the edge constraints
and the pair constraints of `D`. -/
noncomputable def inst3 (D : List (Fin X.n × Fin X.n)) : OrderInst ℚ[X] :=
  ⟨X.n, fun _ => 0, fun _ => X.n - 1, [],
    X.edges.map (fun e => X.edgeC e.1 e.2 e) ++ D.map fun p => pairC p.1 p.2⟩

/-- The label `a_v` (index `v`) of (iv). -/
def la (v : Fin X.n) : Fin (2 * X.n) := ⟨v, by omega⟩
/-- The colour `σ_v` (index `n + v`) of (iv). -/
def lσ (v : Fin X.n) : Fin (2 * X.n) := ⟨X.n + v, by omega⟩

/-- **The instance of the proof of (iv)** for `s` and `q`: labels `a_v` with domain `{0, …, q-1}`
(empty for `q = 0`), colours `σ_v` with domain `{1, …, s}`; for every edge `uv` the constraint on
`a_u, a_v, σ_u, σ_v` with value `0` if `a_u = a_v` and `σ_u ≠ σ_v`, and the value of the edge
constraint otherwise; the pair constraints of `D`. -/
noncomputable def inst4 (D : List (Fin X.n × Fin X.n)) (s q : ℕ) : OrderInst ℚ[X] :=
  ⟨2 * X.n, fun k => if (k : ℕ) < X.n then (if q = 0 then 1 else 0) else 1,
    fun k => if (k : ℕ) < X.n then q - 1 else s, [],
    X.edges.map (fun e =>
        ocOfLt {X.la e.1, X.la e.2, X.lσ e.1, X.lσ e.2} fun lt =>
          if eqOn lt (X.la e.1) (X.la e.2) && !eqOn lt (X.lσ e.1) (X.lσ e.2) then 0
          else if eqOn lt (X.la e.1) (X.la e.2) then zpow (X.κeq e.1 e.2)
          else zpow (X.κne e.1 e.2)) ++
      D.map fun p => pairC (X.la p.1) (X.la p.2)⟩

end PGraph

/-- **cor:partitions**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof (technical report; journal table `tab:enc-orders`): a label `a_v` per vertex and the
edge constraints (`z^{κ^≠}` if `a_u ≠ a_v`, `z^{κ^=}` if `a_u = a_v`). (i) thm:order-csp with `ℋ = ∅`,
`r = m`: a partition into `j` blocks arises from `j!` surjections, so the coefficient of `z^h` is `j!`
times the count. (ii) domains `{0, …, n-1}`, comparisons `a_{u_i} < a_{u_{i+1}}`, lem:polynomial-values
with `n0 = n`, `m0 = p - 1`, `r = m`; (iii) domains `{0, …, n-1}`, pair constraints,
lem:polynomial-values with `n0 = n`, `m0 = 0`, `r = m + p`; in both, the coefficients are nonnegative
and the least power of `z` with a nonzero coefficient is the least cost. (iv) colours `σ_v ∈ [s]`
(`s ∈ [n+1]`), labels in `{0, …, q-1}` (`q ≤ n`), lem:polynomial-values with `n0 = 2n`, `m0 = 0`,
`r = m + p`, then lem:surjections for `f` alone: the coefficient of `s^j z^h` of
`Σ_{i=0}^j (-1)^{j-i} C(j,i) Z(𝓘_{s,i})` is `j!` times the count; interpolate in `s`.

Formal: for fixed `C ≥ 1` there is `c` such that for every graph with costs `≤ n^C`:
(i) `j! · count1 j h` is the coefficient of `z^h` of `surjSum j` of `data1`, which satisfies the
hypotheses of `ThmOrderCspR` (`B = 2`, encoding `≤ (n+1)^c` for `n ≥ 1`) with `ℋ = ∅`, `r = m`;
(ii) for a list `us` of terminals without repetitions, `LeastRead (Z(inst2 us))` of the costs of the
partitions that separate the terminals, and `inst2 us` is in the class of `LemPolynomialValuesR`
(`B = 2`, `C`, degree bound `n^C`, encoding `≤ (n+1)^c` for `n ≥ 1`) with `n0 = n`, `m0 = p - 1`,
`r = m`;
(iii) the same for a list `D` of pairs without repetitions and `inst3 D`, with `m0 = 0`, `r = m + p`;
(iv) for `D` without repetitions and `1 ≤ j ≤ n`, `j! · count4 D j h` is
`Σ_{s ∈ [n+1]} ν_{j,s} Σ_{i=0}^j (-1)^{j-i} C(j,i) [z^h] Z(inst4 D s i)` (`ν = Batch1.nu n`), and every
`inst4 D s i` (`s ∈ [n+1]`, `i ≤ n`) is in the class of `LemPolynomialValuesR` (`B = 4`, `C`, degree
bound `(2n)^C`, encoding `≤ (2n)^c` for `n ≥ 1`) with `n0 = 2n`, `m0 = 0`, `r = m + p`.

Deviations. (a) Partitions are Mathlib `Finpartition`s of `Fin n` (blocks nonempty). (b) "The least
cost" is read through `LeastRead`: `Z ≠ 0` exactly if a feasible partition exists (always in (ii);
in (iii) unless a pair is `(u, u)`), and then the trailing degree is the least cost. (c) Terminals and
pairs are lists without repetitions (sets, as in the paper). (d) In (i) to (iii) the encoding bound
is `(n0+1)^c` rather than `n0^c` (`n0 = n`): at `n = 1`, `D = [(0,0)]` gives encoding length
`≥ 2 > 1^c` (`Proofs/Batch4Counter.lean`); `(n+1)^c ≤ n^{2c}` for `n ≥ 2`. -/
def CorPartitionsR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ X : PGraph, X.CostsOk C →
    ((∀ j h : ℕ, ((j.factorial * X.count1 j h : ℕ) : ℚ) = (X.data1.surjSum j).coeff h) ∧
      (∀ g ∈ X.data1.C, g.scope.card ≤ 2) ∧
      OrderInst.DegBound (X.data1.n ^ C) (X.data1.boxInst X.data1.n) ∧
      (1 ≤ X.n → X.data1.encLen ≤ (X.data1.n + 1) ^ c) ∧
      X.data1.n = X.n ∧ X.data1.H = [] ∧ X.data1.C.length = X.m) ∧
    (∀ us : List (Fin X.n), us.Nodup →
      LeastRead (X.inst2 us).Z {h | ∃ P, X.SepTerm us P ∧ X.cost P = h} ∧
      (X.inst2 us).InClass 2 C ∧ OrderInst.DegBound ((X.inst2 us).n0 ^ C) (X.inst2 us) ∧
      (1 ≤ X.n → OrderInst.encLenBy polyBits (X.inst2 us) ≤ ((X.inst2 us).n0 + 1) ^ c) ∧
      (X.inst2 us).n0 = X.n ∧ (X.inst2 us).m0 = us.length - 1 ∧ (X.inst2 us).r = X.m) ∧
    (∀ D : List (Fin X.n × Fin X.n), D.Nodup →
      LeastRead (X.inst3 D).Z {h | ∃ P, X.SepPairs D P ∧ X.cost P = h} ∧
      (X.inst3 D).InClass 2 C ∧ OrderInst.DegBound ((X.inst3 D).n0 ^ C) (X.inst3 D) ∧
      (1 ≤ X.n → OrderInst.encLenBy polyBits (X.inst3 D) ≤ ((X.inst3 D).n0 + 1) ^ c) ∧
      (X.inst3 D).n0 = X.n ∧ (X.inst3 D).m0 = 0 ∧ (X.inst3 D).r = X.m + D.length) ∧
    (∀ D : List (Fin X.n × Fin X.n), D.Nodup →
      (∀ j h : ℕ, 1 ≤ j → j ≤ X.n →
        ((j.factorial * X.count4 D j h : ℕ) : ℚ) =
          ∑ s ∈ Finset.Icc 1 (X.n + 1), nu X.n j s *
            ∑ i ∈ Finset.range (j + 1),
              (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * ((X.inst4 D s i).Z.coeff h)) ∧
      ∀ s i : ℕ, 1 ≤ s → s ≤ X.n + 1 → i ≤ X.n →
        (X.inst4 D s i).InClass 4 C ∧
        OrderInst.DegBound ((X.inst4 D s i).n0 ^ C) (X.inst4 D s i) ∧
        (1 ≤ X.n → OrderInst.encLenBy polyBits (X.inst4 D s i) ≤ (X.inst4 D s i).n0 ^ c) ∧
        (X.inst4 D s i).n0 = 2 * X.n ∧ (X.inst4 D s i).m0 = 0 ∧
        (X.inst4 D s i).r = X.m + D.length)

/-- Binary length of a list of pairs of vertices. -/
def pairsLen {n : ℕ} (D : List (Fin n × Fin n)) : ℕ := D.length * (2 * Nat.size n + 2)

/-- Binary length of a list of vertices. -/
def vertsLen {n : ℕ} (us : List (Fin n)) : ℕ := us.length * (Nat.size n + 1)

/-- The problem of cor:partitions (i): graph with costs, `j`, `h`. -/
noncomputable def part1Problem : Problem where
  Inp := PGraph × ℕ × ℕ
  Out := ℕ
  spec x := x.1.count1 x.2.1 x.2.2
  size x := x.1.len + Nat.size x.2.1 + Nat.size x.2.2

open Classical in
/-- The problem of cor:partitions (ii): graph with costs and terminals; output the least cost of a
partition that separates the terminals (`sInf` of the feasible costs; the set is nonempty). -/
noncomputable def part2Problem : Problem where
  Inp := Σ X : PGraph, List (Fin X.n)
  Out := ℕ
  spec x := sInf {h | ∃ P, x.1.SepTerm x.2 P ∧ x.1.cost P = h}
  size x := x.1.len + vertsLen x.2

open Classical in
/-- The problem of cor:partitions (iii): graph with costs and pairs; output the least cost of a
partition that separates the pairs. -/
noncomputable def part3Problem : Problem where
  Inp := Σ X : PGraph, List (Fin X.n × Fin X.n)
  Out := ℕ
  spec x := sInf {h | ∃ P, x.1.SepPairs x.2 P ∧ x.1.cost P = h}
  size x := x.1.len + pairsLen x.2

/-- The problem of cor:partitions (iv): graph with costs, pairs, `j`, `h`. -/
noncomputable def part4Problem : Problem where
  Inp := Σ X : PGraph, List (Fin X.n × Fin X.n) × ℕ × ℕ
  Out := ℕ
  spec x := x.1.count4 x.2.1 x.2.2.1 x.2.2.2
  size x := x.1.len + pairsLen x.2.1 + Nat.size x.2.2.1 + Nat.size x.2.2.2

/-- **cor:partitions** (cuts and clusterings). Tier **T** (stated, not to be proved in this model).
**Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `C ≥ 1` be fixed, and let `G` be a simple graph with `n` vertices and `m` edges, in which
every edge `e` has costs `κ^≠_e, κ^=_e ∈ {0, …, n^C}`. … (i) For every `j ∈ [n]` and every integer
`h`, the number of partitions of `V(G)` into `j` nonempty blocks of cost `h` can be computed in
polynomial space and time `2^{O(τ(n+m))}`. (ii) For a set `{u_1, …, u_p} ⊆ V(G)` of terminals, the
least cost of a partition of `V(G)` in which no two terminals lie in the same block can be computed in
polynomial space and time `2^{O(τ(n+m))}`. (iii) For a set `D` of `p` pairs of vertices, the least
cost of a partition of `V(G)` in which the two vertices of every pair lie in different blocks can be
computed in polynomial space and time `2^{O(τ(n+m+p))}`. (iv) For a set `D` of `p ≥ 0` pairs of
vertices, every `j ∈ [n]` and every integer `h`, the number of partitions of `V(G)` into `j` nonempty
blocks of cost `h` that each induce a connected subgraph of `G` and in which the two vertices of every
pair of `D` lie in different blocks can be computed in polynomial space and time `2^{O(τ(n+m+p))}`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, the four bounds on the inputs with costs `≤ n^C`; in (i),
(iv) `j ∈ [n]` and `h ≤ m n^C`; in (ii) terminals without repetitions; in (iii), (iv) pairs without
repetitions, and in (iii) pairs of distinct vertices.

Deviations. (a) Space out of scope. (b) `h ≤ m n^C` (the range where the counts can be nonzero).
(c) In (iii) the pairs consist of distinct vertices (otherwise there is no feasible partition and no
least cost; the paper's "pairs of vertices" are pairs of distinct vertices). (d) Finite inputs: the
cost tables are `0` off the edges `uv`, `u < v` (those values are never read and are not in `len`). -/
def CorPartitions (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    M.WithinExp part1Problem
      {x | x.1.CostsOk C ∧ (∀ u v, ¬ (u < v ∧ x.1.G.Adj u v) →
          x.1.κne u v = 0 ∧ x.1.κeq u v = 0) ∧
        1 ≤ x.2.1 ∧ x.2.1 ≤ x.1.n ∧ x.2.2 ≤ x.1.m * x.1.n ^ C}
      (fun x => tau (x.1.n + x.1.m)) ∧
    M.WithinExp part2Problem
      {x | x.1.CostsOk C ∧ (∀ u v, ¬ (u < v ∧ x.1.G.Adj u v) →
          x.1.κne u v = 0 ∧ x.1.κeq u v = 0) ∧ x.2.Nodup}
      (fun x => tau (x.1.n + x.1.m)) ∧
    M.WithinExp part3Problem
      {x | x.1.CostsOk C ∧ (∀ u v, ¬ (u < v ∧ x.1.G.Adj u v) →
          x.1.κne u v = 0 ∧ x.1.κeq u v = 0) ∧ x.2.Nodup ∧
        ∀ p ∈ x.2, p.1 ≠ p.2}
      (fun x => tau (x.1.n + x.1.m + x.2.length)) ∧
    M.WithinExp part4Problem
      {x | x.1.CostsOk C ∧ (∀ u v, ¬ (u < v ∧ x.1.G.Adj u v) →
          x.1.κne u v = 0 ∧ x.1.κeq u v = 0) ∧
        x.2.1.Nodup ∧ 1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.1.n ∧
        x.2.2.2 ≤ x.1.m * x.1.n ^ C}
      (fun x => tau (x.1.n + x.1.m + x.2.1.length))

/-! ## cor:all-multicuts -/

/-- A multigraph on `Fin n` (loops and parallel edges allowed) with edge costs. -/
structure MGraph where
  /-- Number of vertices. -/
  n : ℕ
  /-- The multigraph. -/
  G : Multigraph n
  /-- Edge costs. -/
  κ : Fin G.m → ℕ

namespace MGraph

variable (X : MGraph)

/-- A binary encoding length: `n`, the edge list, the costs. -/
def len : ℕ := X.n + 1 + X.G.m * (2 * Nat.size X.n + 2) + ∑ e, (Nat.size (X.κ e) + 1)

/-- `u` and `v` lie in one component of `(V(G), E(G) ∖ F)`. -/
def Joined (F : Finset (Fin X.G.m)) (u v : Fin X.n) : Prop := (X.G.spanning Fᶜ).Reachable u v

open Classical in
/-- The number of sets `F ⊆ E(G)` with `|F| = s`, `κ(F) = h`, `(V(G), E(G) ∖ F)` with `c` components,
the two vertices of every pair of `D` in different components, and the vertices of `T` in `|T|`
different components. -/
noncomputable def count (D : List (Fin X.n × Fin X.n)) (T : List (Fin X.n)) (s h c : ℕ) : ℕ :=
  (Finset.univ.filter fun F : Finset (Fin X.G.m) =>
    F.card = s ∧ costOf X.κ F = h ∧ X.G.k Fᶜ = c ∧ (∀ p ∈ D, ¬ X.Joined F p.1 p.2) ∧
      T.Pairwise fun t t' => ¬ X.Joined F t t').card

section idx
/-- The label `a_v` (index `v`) of `𝓘_{q,y,w}`. -/
def ma (v : Fin X.n) : Fin (2 * X.n + X.G.m + 1) := ⟨v, by omega⟩
/-- The colour `σ_v` (index `n + v`). -/
def mσ (v : Fin X.n) : Fin (2 * X.n + X.G.m + 1) := ⟨X.n + v, by omega⟩
/-- The Boolean variable `x_e` (index `2n + e`). -/
def mx (e : Fin X.G.m) : Fin (2 * X.n + X.G.m + 1) := ⟨2 * X.n + e, by omega⟩
/-- `⊥` (index `2n + m`). -/
def mbot : Fin (2 * X.n + X.G.m + 1) := ⟨2 * X.n + X.G.m, by omega⟩
end idx

/-- **The instance `𝓘_{q,y,w}`** of the proof of cor:all-multicuts: labels `a_v ∈ {0, …, q-1}`,
colours `σ_v ∈ {1, …, y}`, Boolean `x_e ∈ {0, 1}`, `⊥ ∈ {0}`; for every edge `e` with ends `u, v`
the constraint on `a_u, a_v, σ_u, σ_v, x_e, ⊥` with value `w z^{κ_e}` if `x_e = 0` (that is, not
`⊥ < x_e`) and, if `x_e = 1`, value `1` if `a_u = a_v` and `σ_u = σ_v` and `0` otherwise; the pair
constraints of `D` on the labels; the comparisons `a_{t_i} < a_{t_{i+1}}`. -/
noncomputable def inst (D : List (Fin X.n × Fin X.n)) (T : List (Fin X.n)) (q y w : ℕ) :
    OrderInst ℚ[X] :=
  ⟨2 * X.n + X.G.m + 1,
    fun k => if (k : ℕ) < X.n then (if q = 0 then 1 else 0)
      else if (k : ℕ) < 2 * X.n then 1 else 0,
    fun k => if (k : ℕ) < X.n then q - 1 else if (k : ℕ) < 2 * X.n then y
      else if (k : ℕ) < 2 * X.n + X.G.m then 1 else 0,
    chainC (T.map X.ma),
    (List.finRange X.G.m).map (fun e =>
        let u := (X.G.edges.get e).1
        let v := (X.G.edges.get e).2
        ocOfLt {X.ma u, X.ma v, X.mσ u, X.mσ v, X.mx e, X.mbot} fun lt =>
          if lt X.mbot (X.mx e) then
            (if eqOn lt (X.ma u) (X.ma v) && eqOn lt (X.mσ u) (X.mσ v) then 1 else 0)
          else Polynomial.C (w : ℚ) * zpow (X.κ e)) ++
      D.map fun p => pairC (X.ma p.1) (X.ma p.2)⟩

end MGraph

/-- **cor:all-multicuts**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: `Z(𝓘_{q,y,w}) = Σ_F w^{|F|} z^{κ(F)} y^{k(A)} N_A(q)`, `A = E ∖ F`; `N_A = 0` unless
`F` is separating, and then `N_A(q)` is, for `q ≥ 1`, the value of a polynomial of degree at most
`k(A)` with leading coefficient `1/p'!`; so the number is `p'!` times the coefficient of
`q^c y^c w^s z^h` of the polynomial `P`, obtained by interpolation in `w`, `y` and `q` from the
values at `q, y ∈ [n+1]`, `w ∈ [m+1]`. `𝓘_{q,y,w}` has `n0 = 2n + m + 1` variables, domains in
`{0, …, n0^C}`, `m0 ≤ n` comparisons, `r = m + p` further constraints on at most six variables,
values of degree `≤ n^C`, and an encoding of length `n0^{O(1)}`.

Formal: for fixed `C ≥ 1` there is `c` such that for every multigraph with costs `≤ n^C`, every list
`D` of pairs and every list `T` of vertices, both without repetitions, and all `s, h, c'`:
`count D T s h c' = p'! Σ_{q,y ∈ [n+1]} Σ_{w ∈ [m+1]} ν_{c',q} ν_{c',y} ν'_{s,w} [z^h] Z(𝓘_{q,y,w})`
(`ν = Batch1.nu n`, `ν' = Batch1.nu m`); and for `q, y ∈ [n+1]`, `w ∈ [m+1]`, `𝓘_{q,y,w}` is in the
class of `LemPolynomialValuesR` (`B = 6`, `C`, degree bound `n0^C`, encoding `≤ n0^c` for `n ≥ 1`) with
`n0 = 2n + m + 1`, `m0 = p' - 1 ≤ n`, `r = m + p`.

Deviations. (a) `D` and `T` are lists without repetitions (sets); the order of `T` fixes the chain of
comparisons. (b) `s, h, c` are natural numbers (for negative values the count is `0`). -/
def CorAllMulticutsR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ (X : MGraph) (D : List (Fin X.n × Fin X.n)) (T : List (Fin X.n)),
    (∀ e, X.κ e ≤ X.n ^ C) → D.Nodup → T.Nodup →
    (∀ s h c' : ℕ, (X.count D T s h c' : ℚ) =
      (T.length.factorial : ℚ) *
        ∑ q ∈ Finset.Icc 1 (X.n + 1), ∑ y ∈ Finset.Icc 1 (X.n + 1), ∑ w ∈ Finset.Icc 1 (X.G.m + 1),
          nu X.n c' q * nu X.n c' y * nu X.G.m s w * (X.inst D T q y w).Z.coeff h) ∧
    ∀ q y w : ℕ, 1 ≤ q → q ≤ X.n + 1 → 1 ≤ y → y ≤ X.n + 1 → 1 ≤ w → w ≤ X.G.m + 1 →
      (X.inst D T q y w).InClass 6 C ∧
      OrderInst.DegBound ((X.inst D T q y w).n0 ^ C) (X.inst D T q y w) ∧
      (1 ≤ X.n → OrderInst.encLenBy polyBits (X.inst D T q y w) ≤ (X.inst D T q y w).n0 ^ c) ∧
      (X.inst D T q y w).n0 = 2 * X.n + X.G.m + 1 ∧
      (X.inst D T q y w).m0 = T.length - 1 ∧ T.length - 1 ≤ X.n ∧
      (X.inst D T q y w).r = X.G.m + D.length

/-- The problem of cor:all-multicuts: multigraph with costs, `D`, `T`, `(s, h, c)`. -/
noncomputable def allMcProblem : Problem where
  Inp := Σ X : MGraph, List (Fin X.n × Fin X.n) × List (Fin X.n) × ℕ × ℕ × ℕ
  Out := ℕ
  spec x := x.1.count x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  size x := x.1.len + pairsLen x.2.1 + vertsLen x.2.2.1 + Nat.size x.2.2.2.1 +
    Nat.size x.2.2.2.2.1 + Nat.size x.2.2.2.2.2

/-- **cor:all-multicuts** (multicuts and multiway cuts). Tier **T** (stated, not to be proved in
this model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `G` be a graph with `n` vertices, `m` edges and edge costs, possibly with loops and
parallel edges, let `D` be a set of `p ≥ 0` pairs of vertices, and let `T ⊆ V(G)` be a set of
`p' ≥ 0` vertices. For all integers `s`, `h` and `c`, the number of sets `F ⊆ E(G)` with `|F| = s` and
`κ(F) = h` such that `(V(G), E(G) ∖ F)` has `c` components, the two vertices of every pair of `D` lie
in different components and the vertices of `T` lie in `p'` different components can be computed in
polynomial space and time `2^{O(τ(n+m+p))}`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, the bound on the inputs with costs `≤ n^C`, `D` and `T`
without repetitions, `s ≤ m`, `h ≤ m n^C`, `c ≤ n`.

Deviations. (a) Space out of scope. (b) Index ranges where the count can be nonzero. -/
def CorAllMulticuts (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    M.WithinExp allMcProblem
      {x | (∀ e, x.1.κ e ≤ x.1.n ^ C) ∧ x.2.1.Nodup ∧ x.2.2.1.Nodup ∧ x.2.2.2.1 ≤ x.1.G.m ∧
        x.2.2.2.2.1 ≤ x.1.G.m * x.1.n ^ C ∧ x.2.2.2.2.2 ≤ x.1.n}
      (fun x => tau (x.1.n + x.1.G.m + x.2.1.length))

/-! ## cor:multicuts -/

/-- A simple graph on `Fin n` with edge costs (the cost of the edge `uv`, `u < v`, is `κ u v`). -/
structure EGraph where
  /-- Number of vertices. -/
  n : ℕ
  /-- The graph. -/
  G : SimpleGraph (Fin n)
  /-- Decidable adjacency. -/
  dec : DecidableRel G.Adj
  /-- Edge costs. -/
  κ : Fin n → Fin n → ℕ

attribute [instance] EGraph.dec

namespace EGraph

variable (X : EGraph)

/-- The graph as a multigraph with edge costs (edges `uv`, `u < v`, in the order of `edgeList`). -/
def toM : MGraph :=
  ⟨X.n, ⟨edgeList X.G⟩, fun e => X.κ ((edgeList X.G).get e).1 ((edgeList X.G).get e).2⟩

/-- `m`. -/
def m : ℕ := (edgeList X.G).length

/-- Costs in `{1, …, n^C}`. -/
def CostsOk (C : ℕ) : Prop := ∀ e ∈ edgeList X.G, 1 ≤ X.κ e.1 e.2 ∧ X.κ e.1 e.2 ≤ X.n ^ C

/-- A binary encoding length: `n`, the adjacency matrix, the costs of the edges. -/
def len : ℕ := X.n + 1 + X.n ^ 2 + ((edgeList X.G).map fun e => Nat.size (X.κ e.1 e.2) + 1).sum

/-- `F` is a multicut of `D`. -/
def IsMulticut (D : List (Fin X.n × Fin X.n)) (F : Finset (Fin X.toM.G.m)) : Prop :=
  ∀ p ∈ D, ¬ X.toM.Joined F p.1 p.2

open Classical in
/-- The answer of cor:multicuts: `none` if there is no multicut, otherwise the least cost of a
multicut and the number of multicuts of least cost. -/
noncomputable def result (D : List (Fin X.n × Fin X.n)) : Option (ℕ × ℕ) :=
  if ∃ F, X.IsMulticut D F then
    let h₀ := sInf {h | ∃ F, X.IsMulticut D F ∧ costOf X.toM.κ F = h}
    some (h₀, (Finset.univ.filter fun F => X.IsMulticut D F ∧ costOf X.toM.κ F = h₀).card)
  else none

end EGraph

/-- **The post-processing** of the proof of cor:multicuts from the counts `tot h` (the sums over `s`
and `c` of the counts of cor:all-multicuts): the least `h ≤ H` with `tot h ≠ 0` and `tot h`, or
`none` if all are `0`. -/
def postMin (tot : ℕ → ℕ) (H : ℕ) : Option (ℕ × ℕ) :=
  ((List.range (H + 1)).find? fun h => tot h != 0).map fun h => (h, tot h)

/-- **cor:multicuts**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "Apply cor:all-multicuts with `T = ∅` for all `s ∈ {0, …, m}`, `h ∈ {0, …, mn^C}` and
`c ∈ [n]`. The least `h` with a nonzero count is the least cost of a multicut of `D`, and the sum over
`s` and `c` of the counts for this `h` counts the multicuts of least cost; if all counts are `0`, no
multicut exists."

Formal: for fixed `C ≥ 1`, every simple graph with `n ≥ 1` vertices and costs in `{1, …, n^C}` and
every list `D` of pairs: `result D = postMin tot (m n^C)` with
`tot h = Σ_{s ≤ m} Σ_{c ∈ [n]} count D [] s h c` (`MGraph.count` of cor:all-multicuts on `toM`).

Deviations. (a) `n ≥ 1` (for `n = 0` the empty multicut leaves `0` components, outside `[n]`). -/
def CorMulticutsR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ (X : EGraph) (D : List (Fin X.n × Fin X.n)), 1 ≤ X.n → X.CostsOk C →
    X.result D = postMin (fun h => ∑ s ∈ Finset.range (X.m + 1), ∑ c ∈ Finset.Icc 1 X.n,
      X.toM.count D [] s h c) (X.m * X.n ^ C)

/-- The problem of cor:multicuts: graph with costs and pairs. -/
noncomputable def mcProblem : Problem where
  Inp := Σ X : EGraph, List (Fin X.n × Fin X.n)
  Out := Option (ℕ × ℕ)
  spec x := x.1.result x.2
  size x := x.1.len + pairsLen x.2

/-- **cor:multicuts** (minimum multicuts). Tier **T** (stated, not to be proved in this model).
**Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `G` be a simple graph with `n` vertices, `m` edges and edge costs `κ_e ≥ 1`, and let `D`
be a set of `p` pairs of vertices. The least cost of a multicut of `D` and the number of multicuts of
`D` of least cost can be computed in polynomial space and time `2^{O(τ(n+m+p))}`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, the bound for `mcProblem` on the inputs with costs in
`{1, …, n^C}` and `D` without repetitions.

Deviations. (a) Space out of scope. (b) The output is `none` if no multicut exists (some pair is
`(u, u)`). (c) Finite inputs: the cost table is `0` off the edges `uv`, `u < v` (those values are
never read and are not in `len`). -/
def CorMulticuts (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    M.WithinExp mcProblem
      {x | x.1.CostsOk C ∧ (∀ u v, ¬ (u < v ∧ x.1.G.Adj u v) → x.1.κ u v = 0) ∧ x.2.Nodup}
      (fun x => tau (x.1.n + x.1.m + x.2.length))

/-! ## cor:edge-multiway-cuts -/

open Classical in
/-- The number of sets `F ⊆ E(G)` with `|F| = s`, `κ(F) = h` such that the vertices of `T` lie in
`|T|` different components of `(V(G), E(G) ∖ F)`. -/
noncomputable def MGraph.mwCount (X : MGraph) (T : List (Fin X.n)) (s h : ℕ) : ℕ :=
  (Finset.univ.filter fun F : Finset (Fin X.G.m) =>
    F.card = s ∧ costOf X.κ F = h ∧ T.Pairwise fun t t' => ¬ X.Joined F t t').card

/-- **cor:edge-multiway-cuts**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "The number of the statement is the sum over `c ∈ [n]` of the numbers of
cor:all-multicuts for `D = ∅` and the set `T` of `p' = p` vertices, each computed in time
`2^{O(τ(n+m))}`."

Formal: for every multigraph with costs and every list `T` of at least two vertices without
repetitions, `mwCount T s h = Σ_{c ∈ [n]} count [] T s h c`; the calls have `p = |D| = 0`.

Deviations: none beyond the common ones. -/
def CorEdgeMultiwayCutsR : Prop :=
  ∀ (X : MGraph) (T : List (Fin X.n)), T.Nodup → 2 ≤ T.length → ∀ s h : ℕ,
    X.mwCount T s h = ∑ c ∈ Finset.Icc 1 X.n, X.count [] T s h c

/-- The problem of cor:edge-multiway-cuts. -/
noncomputable def mwProblem : Problem where
  Inp := Σ X : MGraph, List (Fin X.n) × ℕ × ℕ
  Out := ℕ
  spec x := x.1.mwCount x.2.1 x.2.2.1 x.2.2.2
  size x := x.1.len + vertsLen x.2.1 + Nat.size x.2.2.1 + Nat.size x.2.2.2

/-- **cor:edge-multiway-cuts**. Tier **T** (stated, not to be proved in this model). **Depends on
`TandonHyp`** (taken as a hypothesis).

Paper: "Let `G` be a graph with `n` vertices, `m` edges and edge costs, possibly with loops and
parallel edges, and let `T ⊆ V(G)` be a set of `p ≥ 2` vertices. For all integers `s` and `h`, the
number of sets `F ⊆ E(G)` with `|F| = s` and `κ(F) = h` such that the vertices of `T` lie in `p`
different components of `(V(G), E(G) ∖ F)` can be computed in polynomial space and time
`2^{O(τ(n+m))}`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, the bound on the inputs with costs `≤ n^C`, `T` without
repetitions and `|T| ≥ 2`, `s ≤ m`, `h ≤ m n^C`.

Deviations. (a) Space out of scope. (b) Index ranges. -/
def CorEdgeMultiwayCuts (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    M.WithinExp mwProblem
      {x | (∀ e, x.1.κ e ≤ x.1.n ^ C) ∧ x.2.1.Nodup ∧ 2 ≤ x.2.1.length ∧ x.2.2.1 ≤ x.1.G.m ∧
        x.2.2.2 ≤ x.1.G.m * x.1.n ^ C}
      (fun x => tau (x.1.n + x.1.G.m))

/-! ## Directed statements: common definitions -/

/-- A component RCSP instance without graphs (`t = 0`): a Boolean instance and clauses. -/
def cd0 (I : BoolInst ℚ) (cl : List (Clause I.nX)) : ComponentRCSPInstance 0 :=
  ⟨I, cl, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- **The constraints of lem:size-cost added to data of thm:directed** (the instances `𝓘[j,j']`): for
every `i < k` a constraint on `w i` with value `j j'^{κ_i}` at `θ` and `1` at `¬θ`; everything else
unchanged. -/
def scDir {t : ℕ} (Dd : DirData t) {k : ℕ} (w : Fin k → Fin Dd.D.I.nX) (θ : Bool)
    (κ : Fin k → ℕ) (j j' : ℕ) : DirData t where
  D :=
    { I := ⟨Dd.D.I.nX, Dd.D.I.cons ++ (List.finRange k).map fun i =>
        ⟨{w i}, fun b => if b ⟨w i, Finset.mem_singleton_self _⟩ = θ then (j : ℚ) * (j' : ℚ) ^ κ i
          else 1⟩⟩
      clauses := Dd.D.clauses
      nv := Dd.D.nv
      G := Dd.D.G
      dec := Dd.D.dec
      var := Dd.D.var }
  nH := Dd.nH
  H := Dd.H
  decH := Dd.decH
  xv := Dd.xv
  r := Dd.r
  W := Dd.W
  T := Dd.T

/-- **The post-processing of lem:size-cost** applied to `P_Π`: `Σ_{j ∈ [N+1]} Σ_{j' ∈ [N^{C+1}+1]}
γ^{s,h}_{j,j'} P_Π(F j j')` for a family `F j j'` of data of thm:directed (`γ = Batch1.gamma N C`). -/
noncomputable def scSum {t : ℕ} (N C : ℕ) (s h : ℤ) (F : ℕ → ℕ → DirData t) (pr : DirProp) :
    MvPolynomial (Fin t) ℚ :=
  ∑ j ∈ Finset.Icc 1 (N + 1), ∑ j' ∈ Finset.Icc 1 (N ^ (C + 1) + 1),
    MvPolynomial.C (gamma N C s h j j') * (F j j').PPi pr

/-- The data-hypotheses of `ThmDirectedR` for `B` and the encoding exponent `c`. -/
def DirOk {t : ℕ} (B c : ℕ) (Dd : DirData t) : Prop := Dd.D.Arity B ∧ Dd.encLen ≤ Dd.S ^ c

/-- The range of `j, j'` used by lem:size-cost with `N` and `C`. -/
def SCRange (N C j j' : ℕ) : Prop := 1 ≤ j ∧ j ≤ N + 1 ∧ 1 ≤ j' ∧ j' ≤ N ^ (C + 1) + 1

/-- A directed graph on `Fin n` (loops allowed, no parallel arcs) with vertex costs. -/
structure DGraph where
  /-- Number of vertices. -/
  n : ℕ
  /-- The directed graph. -/
  H : Digraph (Fin n)
  /-- Decidable adjacency (`H` is an input). -/
  dec : DecidableRel H.Adj
  /-- Vertex costs. -/
  κ : Fin n → ℕ

attribute [instance] DGraph.dec

namespace DGraph

variable (X : DGraph)

/-- A binary encoding length: `n`, the adjacency matrix, the costs. -/
def len : ℕ := X.n + 1 + X.n ^ 2 + ∑ v, (Nat.size (X.κ v) + 1)

/-- The simple graph `G` underlying `H`, without loops. -/
def und : SimpleGraph (Fin X.n) := SimpleGraph.fromRel X.H.Adj

instance : DecidableRel X.und.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ (X.H.Adj a b ∨ X.H.Adj b a)) (SimpleGraph.fromRel_adj _ a b).symm

end DGraph

/-- The `q`-fold disjoint union of copies of `H`: vertex `xq i v` (`Batch3.xq`, index `v + n i`) is
the copy of `v` in copy `i`; arcs inside the copies. -/
def copies {n : ℕ} (q : ℕ) (H : Digraph (Fin n)) [DecidableRel H.Adj] : Digraph (Fin (q * n)) :=
  Digraph.mk' fun a b =>
    decide ((finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 ∧
      H.Adj (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2)

instance {n q : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj] : DecidableRel (copies q H).Adj :=
  inferInstanceAs (DecidableRel (Digraph.mk' _).Adj)

/-! ## cor:dfvs -/

namespace Dfvs

variable (X : DGraph)

/-- **The data of the proof of cor:dfvs** for thm:directed (i) with `t = 0`: a variable `x_v` for
every vertex (`x_v = v`), no constraints, no clauses, `H` with the variables `x_v`; `r` is an
arbitrary vertex (unused in (i)), `W = T = ∅`. -/
def base (r : Fin X.n) : DirData 0 := ⟨cd0 ⟨X.n, []⟩ [], X.n, X.H, X.dec, id, r, ∅, ∅⟩

/-- With the constraints of lem:size-cost: `W = {x_v}`, `θ_{x_v} = 0`, the costs `κ_v`. -/
def inst (r : Fin X.n) (j j' : ℕ) : DirData 0 := scDir (base X r) id false X.κ j j'

open Classical in
/-- The number of sets `Y ⊆ V(H)` with `|Y| = s`, `κ(Y) = h` such that `H - Y` has no directed
cycle. -/
noncomputable def count (s h : ℤ) : ℕ :=
  (Finset.univ.filter fun Y : Finset (Fin X.n) =>
    (Y.card : ℤ) = s ∧ (costOf X.κ Y : ℤ) = h ∧ AcyclicOn X.H (↑Yᶜ : Set (Fin X.n))).card

end Dfvs

/-- **cor:dfvs**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "Take a variable `x_v` for every vertex `v` and no constraints, and apply
thm:directed (i) with `t = 0` and lem:size-cost with `W = {x_v : v ∈ V(H)}` and `θ_{x_v} = 0`. Then
`D_φ = H - Y` for the set `Y` of vertices `v` with `φ(x_v) = 0`, and `S ≤ 3n`."

Formal: for fixed `C ≥ 1` there is `c` such that for every `H` with `n ≥ 1` vertices, costs `≤ n^C`
and every (unused) root `r`: for all integers `s, h` the count is the constant coefficient of
`Σ_{j,j'} γ^{s,h}_{j,j'} P_{(i)}(Dfvs.inst r j j')` (lem:size-cost with `N = n`); and for `j, j'` in
the range of lem:size-cost, `Dfvs.inst r j j'` satisfies the hypotheses of `ThmDirectedR` with
`B = 1` and `S ≤ 3n`.

Deviations. (a) The root `r` of thm:directed is irrelevant for (i) and universally quantified.
(b) `n ≥ 1` (thm:directed needs `n_H ≥ 1`; for `n = 0` the count is trivial). -/
def CorDfvsR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ (X : DGraph) (r : Fin X.n), CostsBounded X.κ X.n C →
    (∀ s h : ℤ, (Dfvs.count X s h : ℚ) =
      MvPolynomial.constantCoeff (scSum X.n C s h (Dfvs.inst X r) .acyclic)) ∧
    ∀ j j' : ℕ, SCRange X.n C j j' → DirOk 1 c (Dfvs.inst X r j j') ∧ (Dfvs.inst X r j j').S ≤ 3 * X.n

/-- The problem of cor:dfvs: `H` with costs, `(s, h)`. -/
noncomputable def dfvsProblem : Problem where
  Inp := DGraph × ℤ × ℤ
  Out := ℕ
  spec x := Dfvs.count x.1 x.2.1 x.2.2
  size x := x.1.len + intBits x.2.1 + intBits x.2.2

/-- The index range where a count by size and cost of sets of vertices can be nonzero. -/
def SHRange (n C : ℕ) (s h : ℤ) : Prop := 0 ≤ s ∧ s ≤ n ∧ 0 ≤ h ∧ h ≤ (n : ℤ) ^ (C + 1)

/-- **cor:dfvs** (directed feedback vertex sets). Tier **T** (stated, not to be proved in this
model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `H` be a directed graph with `n` vertices and vertex costs, possibly with loops but
without parallel arcs. For all integers `s` and `h`, the number of sets `Y ⊆ V(H)` with `|Y| = s` and
`κ(Y) = h` such that `H - Y` has no directed cycle can be computed in polynomial space and time
`2^{O(τ̂(n))}`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, the bound on the inputs with costs `≤ n^C` and
`0 ≤ s ≤ n`, `0 ≤ h ≤ n^{C+1}`.

Deviations. (a) Space out of scope. (b) Index range where the count can be nonzero. -/
def CorDfvs (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    M.WithinExp dfvsProblem {x | CostsBounded x.1.κ x.1.n C ∧ SHRange x.1.n C x.2.1 x.2.2}
      (fun x => tauHat x.1.n)

/-! ## thm:strong-sets and cor:rooted-sets -/

namespace Strong

variable (X : DGraph)

/-- **The data of the proofs of thm:strong-sets and cor:rooted-sets**: a variable `x_v` per vertex,
the clause `x_v ∨ x_v` for every `v ∈ T`, `H` with the variables `x_v`, the root `r`, `W = T = ∅`
(the sets of (v), unused). -/
def base (T : Finset (Fin X.n)) (r : Fin X.n) : DirData 0 :=
  ⟨cd0 ⟨X.n, []⟩ (((List.finRange X.n).filter (· ∈ T)).map fun v => ⟨v, true, v, true⟩),
    X.n, X.H, X.dec, id, r, ∅, ∅⟩

/-- With the constraints of lem:size-cost: `W = {x_v}`, `θ_{x_v} = 1`, the costs `κ_v`. -/
def inst (T : Finset (Fin X.n)) (r : Fin X.n) (j j' : ℕ) : DirData 0 :=
  scDir (base X T r) id true X.κ j j'

open Classical in
/-- thm:strong-sets: the number of sets `U ⊇ T` with `|U| = s`, `κ(U) = h` such that `H[U]` is
strongly connected and nonempty (`strong = true`), respectively every arc of `H[U]` lies on a
directed cycle of `H[U]` (`strong = false`). -/
noncomputable def count (strong : Bool) (T : Finset (Fin X.n)) (s h : ℤ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin X.n) =>
    T ⊆ U ∧ (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧
      (if strong then StrongOn X.H (↑U : Set (Fin X.n)) else CyclicOn X.H (↑U : Set (Fin X.n)))).card

open Classical in
/-- cor:rooted-sets: the number of sets `U ⊇ T ∪ {r}` with `|U| = s`, `κ(U) = h` such that every
vertex of `U` is reachable from `r` in `H[U]`. -/
noncomputable def rootedCount (T : Finset (Fin X.n)) (r : Fin X.n) (s h : ℤ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin X.n) =>
    insert r T ⊆ U ∧ (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧
      ∀ v ∈ U, ReachIn X.H (↑U : Set (Fin X.n)) r v).card

end Strong

/-- **thm:strong-sets**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "Take a variable `x_v` for every vertex `v` and the clause `x_v ∨ x_v` for every
`v ∈ T`, and apply thm:directed (iii) and (ii) with `t = 0` and lem:size-cost with
`W = {x_v : v ∈ V(H)}` and `θ_{x_v} = 1`. Then `D_φ = H[U]` for the set `U ⊇ T` of vertices `v` with
`φ(x_v) = 1`, and `S ≤ 3n`."

Formal: for fixed `C ≥ 1` there is `c` such that for every `H` with costs `≤ n^C`, every `T` and every
(unused) root `r`: both counts are the constant coefficients of `Σ_{j,j'} γ^{s,h}_{j,j'} P_Π` of
`Strong.inst T r j j'` (lem:size-cost with `N = n`), for `Π` = (iii) and (ii); for `j, j'` in range
the instance satisfies the hypotheses of `ThmDirectedR` with `B = 1` and `S ≤ 3n`.

Deviations. (a) As in `CorDfvsR`. -/
def ThmStrongSetsR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ (X : DGraph) (T : Finset (Fin X.n)) (r : Fin X.n),
    CostsBounded X.κ X.n C →
    (∀ s h : ℤ,
      (Strong.count X true T s h : ℚ) =
        MvPolynomial.constantCoeff (scSum X.n C s h (Strong.inst X T r) .strong) ∧
      (Strong.count X false T s h : ℚ) =
        MvPolynomial.constantCoeff (scSum X.n C s h (Strong.inst X T r) .cyclic)) ∧
    ∀ j j' : ℕ, SCRange X.n C j j' →
      DirOk 1 c (Strong.inst X T r j j') ∧ (Strong.inst X T r j j').S ≤ 3 * X.n

/-- The problem of thm:strong-sets: `H` with costs, `T`, the kind (`true`: strongly connected),
`(s, h)`. -/
noncomputable def strongProblem : Problem where
  Inp := Σ X : DGraph, Finset (Fin X.n) × Bool × ℤ × ℤ
  Out := ℕ
  spec x := Strong.count x.1 x.2.2.1 x.2.1 x.2.2.2.1 x.2.2.2.2
  size x := x.1.len + x.1.n + 1 + intBits x.2.2.2.1 + intBits x.2.2.2.2

/-- **thm:strong-sets** (strongly connected induced subgraphs). Tier **T** (stated, not to be proved
in this model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `H` be a directed graph with `n` vertices and vertex costs, possibly with loops but
without parallel arcs, and let `T ⊆ V(H)`. For all integers `s` and `h`, each of the following
numbers can be computed in polynomial space and time `2^{O(τ̂(n))}`: the number of sets `U ⊇ T` of
vertices with `|U| = s` and `κ(U) = h` such that `H[U]` is strongly connected and nonempty; the number
of sets `U ⊇ T` of vertices with `|U| = s` and `κ(U) = h` such that every arc of `H[U]` lies on a
directed cycle of `H[U]`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, the bound on the inputs with costs `≤ n^C` and the index
range of `SHRange`.

Deviations. (a) Space out of scope. (b) Index range. -/
def ThmStrongSets (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    M.WithinExp strongProblem
      {x | CostsBounded x.1.κ x.1.n C ∧ SHRange x.1.n C x.2.2.2.1 x.2.2.2.2}
      (fun x => tauHat x.1.n)

/-- **cor:rooted-sets**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "As for thm:strong-sets, with thm:directed (iv), which requires `r ∈ U`."

Formal: as `ThmStrongSetsR`, with `Π` = (iv) and the root `r` of the statement.

Deviations: none beyond the common ones. -/
def CorRootedSetsR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ (X : DGraph) (T : Finset (Fin X.n)) (r : Fin X.n),
    CostsBounded X.κ X.n C →
    (∀ s h : ℤ, (Strong.rootedCount X T r s h : ℚ) =
      MvPolynomial.constantCoeff (scSum X.n C s h (Strong.inst X T r) .rooted)) ∧
    ∀ j j' : ℕ, SCRange X.n C j j' →
      DirOk 1 c (Strong.inst X T r j j') ∧ (Strong.inst X T r j j').S ≤ 3 * X.n

/-- The problem of cor:rooted-sets: `H` with costs, `T`, `r`, `(s, h)`. -/
noncomputable def rootedProblem : Problem where
  Inp := Σ X : DGraph, Finset (Fin X.n) × Fin X.n × ℤ × ℤ
  Out := ℕ
  spec x := Strong.rootedCount x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  size x := x.1.len + x.1.n + Nat.size x.1.n + intBits x.2.2.2.1 + intBits x.2.2.2.2

/-- **cor:rooted-sets** (sets reachable from a root). Tier **T** (stated, not to be proved in this
model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `H`, `κ` and `T` be as in thm:strong-sets, and let `r` be a vertex. For all integers `s`
and `h`, the number of sets `U ⊇ T ∪ {r}` of vertices with `|U| = s` and `κ(U) = h` such that every
vertex of `U` is reachable from `r` in `H[U]` can be computed in polynomial space and time
`2^{O(τ̂(n))}`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, the bound on the inputs with costs `≤ n^C` and the index
range of `SHRange`.

Deviations. (a) Space out of scope. (b) Index range. -/
def CorRootedSets (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    M.WithinExp rootedProblem
      {x | CostsBounded x.1.κ x.1.n C ∧ SHRange x.1.n C x.2.2.2.1 x.2.2.2.2}
      (fun x => tauHat x.1.n)

/-! ## cor:directed-counts -/

namespace DCounts

variable (X : DGraph)

/-- `x_v` (index `v`) among the `2n` variables. -/
def vx (v : Fin X.n) : Fin (X.n + X.n) := Fin.castAdd X.n v
/-- `x'_v` (index `n + v`). -/
def vx' (v : Fin X.n) : Fin (X.n + X.n) := Fin.natAdd X.n v

/-- The clauses `x_v ∨ x'_v` and `¬x_v ∨ ¬x'_v` for every vertex (so that `x'_v = 1 - x_v`). -/
def pairClauses : List (Clause (X.n + X.n)) :=
  (List.finRange X.n).flatMap fun v =>
    [⟨vx X v, true, vx' X v, true⟩, ⟨vx X v, false, vx' X v, false⟩]

/-- The clauses `x_v ∨ x_v` for `v ∈ K`. -/
def keepClauses (K : Finset (Fin X.n)) : List (Clause (X.n + X.n)) :=
  ((List.finRange X.n).filter (· ∈ K)).map fun v => ⟨vx X v, true, vx X v, true⟩

/-- The clauses `¬x'_u ∨ ¬x'_v` for the edges `uv` of `G`. -/
def indepClauses : List (Clause (X.n + X.n)) :=
  (edgeList X.und).map fun e => ⟨vx' X e.1, false, vx' X e.2, false⟩

/-- **The data of the proof of (i)**: variables `x_v, x'_v`, the pair clauses, `x_v ∨ x_v` for
`v ∈ W ∪ T`, `H` with the variables `x_v`, the sets `W` and `T` of thm:directed (v); `r` arbitrary
(unused). -/
def base1 (W T : Finset (Fin X.n)) (r : Fin X.n) : DirData 0 :=
  ⟨cd0 ⟨X.n + X.n, []⟩ (pairClauses X ++ keepClauses X (W ∪ T)), X.n, X.H, X.dec, vx X, r, W, T⟩

/-- **The data of the proof of (ii), connected sets**: the pair clauses and `t = 1`, `G_1 = G` with
the variables `x'_v`. -/
def base2c (r : Fin X.n) : DirData 1 :=
  ⟨⟨⟨X.n + X.n, []⟩, pairClauses X, fun _ => X.n, fun _ => X.und, fun _ => inferInstance,
    fun _ => vx' X⟩, X.n, X.H, X.dec, vx X, r, ∅, ∅⟩

/-- **The data of the proof of (ii), independent sets**: the pair clauses and `¬x'_u ∨ ¬x'_v` for
the edges `uv` of `G`, `t = 0`. -/
def base2i (r : Fin X.n) : DirData 0 :=
  ⟨cd0 ⟨X.n + X.n, []⟩ (pairClauses X ++ indepClauses X), X.n, X.H, X.dec, vx X, r, ∅, ∅⟩

/-- lem:size-cost on the data above: `W = {x'_v}`, `θ_{x'_v} = 1`, the costs `κ_v`. -/
def withSC {t : ℕ} (Dd : DirData t) (h : Dd.D.I.nX = X.n + X.n) (j j' : ℕ) : DirData t :=
  scDir Dd (fun v => Fin.cast h.symm (vx' X v)) true X.κ j j'

open Classical in
/-- (i): sets `Y ⊆ V(H) ∖ (W ∪ T)` with `|Y| = s`, `κ(Y) = h` such that `H - Y` has no directed path
from a vertex of `W` to a vertex of `T`. -/
noncomputable def cutCount (W T : Finset (Fin X.n)) (s h : ℤ) : ℕ :=
  (Finset.univ.filter fun Y : Finset (Fin X.n) =>
    Disjoint Y (W ∪ T) ∧ (Y.card : ℤ) = s ∧ (costOf X.κ Y : ℤ) = h ∧
      ∀ w ∈ W, ∀ u ∈ T, ¬ ReachIn X.H (↑Yᶜ : Set (Fin X.n)) w u).card

open Classical in
/-- (ii): sets `Y` with `|Y| = s`, `κ(Y) = h`, `H - Y` without directed cycle and `G[Y]` connected and
nonempty (`conn = true`), respectively `Y` independent in `G` (`conn = false`). -/
noncomputable def fbCount (conn : Bool) (s h : ℤ) : ℕ :=
  (Finset.univ.filter fun Y : Finset (Fin X.n) =>
    (Y.card : ℤ) = s ∧ (costOf X.κ Y : ℤ) = h ∧ AcyclicOn X.H (↑Yᶜ : Set (Fin X.n)) ∧
      (if conn then (X.und.induce (↑Y : Set (Fin X.n))).Connected
        else ∀ u ∈ Y, ∀ v ∈ Y, ¬ X.und.Adj u v)).card

open Classical in
/-- (iii): the number of maps `χ : V(H) → [k]` (here `Fin k`) such that `H[χ⁻¹(i)]` has no directed
cycle for every `i`. -/
noncomputable def colCount (k : ℕ) : ℕ :=
  (Finset.univ.filter fun χ : Fin X.n → Fin k =>
    ∀ i, AcyclicOn X.H {v | χ v = i}).card

/-- **The data of the proof of (iii)**: `H'`, the disjoint union of `k` copies of `H`, the copy `i` of
`v` with the variable `x_{v,i}` (index `xq i v`, the index of the vertex), for every vertex `v` the
constraint on `x_{v,1}, …, x_{v,k}` with value `1` if exactly one of them is `1` and `0` otherwise;
no clauses; `r` arbitrary (unused). -/
def baseCol (k : ℕ) (r : Fin (k * X.n)) : DirData 0 :=
  ⟨cd0 ⟨k * X.n, (List.finRange X.n).map fun v =>
      bcOf (Finset.univ.image fun i : Fin k => xq i v) fun b =>
        if ((List.finRange k).filter fun i => b (xq i v)).length = 1 then 1 else 0⟩ [],
    k * X.n, copies k X.H, inferInstance, id, r, ∅, ∅⟩

end DCounts

/-- **cor:directed-counts**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: (i), (ii): variables `x_v, x'_v` with the clauses `x_v ∨ x'_v`, `¬x_v ∨ ¬x'_v`, `H` with
the variables `x_v`, `Y = {v : x'_v = 1}` (`D_φ = H - Y`), lem:size-cost with `W = {x'_v}`, `θ = 1`;
`S ≤ 5n`. (i): clauses `x_v ∨ x_v` for `v ∈ W ∪ T` and thm:directed (v) with `W` and `T`. (ii): (i)
with `t = 1`, `G_1 = G` with the variables `x'_v`, coefficient of `y_1^1`; or `t = 0` and the clauses
`¬x'_u ∨ ¬x'_v` for the edges `uv` of `G`. (iii): `k` disjoint copies of `H` with variables `x_{v,i}`
and the constraints "exactly one `x_{v,i}` is `1`"; thm:directed (i) with `t = 0`, `B = k`, `L = kn`,
`S = 3kn`.

Formal: for fixed `C ≥ 1` there is `c` such that for every `H` with `n ≥ 1` vertices and costs
`≤ n^C`, every (unused) root `r`, and all integers `s, h`:
(i) for disjoint `W, T` the count is the constant coefficient of `Σ γ P_{(v)}` of the instances of
`base1 W T r` with lem:size-cost (`N = n`);
(ii) the connected count is the coefficient of `y_1^1` of `Σ γ P_{(i)}` of `base2c r` with
lem:size-cost, and the independent count the constant coefficient of `Σ γ P_{(i)}` of `base2i r`
with lem:size-cost;
for `j, j'` in range all these instances satisfy the hypotheses of `ThmDirectedR` with `B = 1` and
`S ≤ 5n`;
(iii) for `k ≥ 1` and every (unused) root `r'` of `H'`, the count is the constant coefficient of
`P_{(i)}` of `baseCol k r'`, which satisfies the hypotheses of `ThmDirectedR` with `B = k` and has
`S = 3kn`.

Deviations. (a) Roots universally quantified (unused). (b) In (iii) colours are `Fin k` for `[k]`.
(c) In (iii) the constant `c` may depend on `k` (it is fixed in the statement). -/
def CorDirectedCountsR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ (X : DGraph) (r : Fin X.n), CostsBounded X.κ X.n C →
    (∀ W T : Finset (Fin X.n), Disjoint W T →
      (∀ s h : ℤ, (DCounts.cutCount X W T s h : ℚ) = MvPolynomial.constantCoeff
        (scSum X.n C s h (DCounts.withSC X (DCounts.base1 X W T r) rfl) .separated)) ∧
      ∀ j j' : ℕ, SCRange X.n C j j' →
        DirOk 1 c (DCounts.withSC X (DCounts.base1 X W T r) rfl j j') ∧
        (DCounts.withSC X (DCounts.base1 X W T r) rfl j j').S ≤ 5 * X.n) ∧
    (∀ s h : ℤ,
      (DCounts.fbCount X true s h : ℚ) =
        (scSum X.n C s h (DCounts.withSC X (DCounts.base2c X r) rfl) .acyclic).coeff
          (Finsupp.single 0 1) ∧
      (DCounts.fbCount X false s h : ℚ) = MvPolynomial.constantCoeff
        (scSum X.n C s h (DCounts.withSC X (DCounts.base2i X r) rfl) .acyclic)) ∧
    (∀ j j' : ℕ, SCRange X.n C j j' →
      DirOk 1 c (DCounts.withSC X (DCounts.base2c X r) rfl j j') ∧
      (DCounts.withSC X (DCounts.base2c X r) rfl j j').S ≤ 5 * X.n ∧
      DirOk 1 c (DCounts.withSC X (DCounts.base2i X r) rfl j j') ∧
      (DCounts.withSC X (DCounts.base2i X r) rfl j j').S ≤ 5 * X.n)

/-- **cor:directed-counts (iii)**, reduction (fixed `k`). Tier **R**. Does not depend on
`TandonHyp`. See `CorDirectedCountsR` for the paper's proof.

Formal: for fixed `k ≥ 1` there is `c` such that for every `H` and every (unused) root `r'` of `H'`:
the count of acyclic `k`-colourings is the constant coefficient of `P_{(i)}` of `baseCol k r'`, which
satisfies the hypotheses of `ThmDirectedR` with `B = k` and has `S = 3kn`.

Deviations: (b), (c) of `CorDirectedCountsR`. -/
def CorDirectedCountsIIIR : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, ∀ (X : DGraph) (r : Fin (k * X.n)),
    (DCounts.colCount X k : ℚ) = MvPolynomial.constantCoeff ((DCounts.baseCol X k r).PPi .acyclic) ∧
    DirOk k c (DCounts.baseCol X k r) ∧ (DCounts.baseCol X k r).S = 3 * k * X.n

/-- The problem of cor:directed-counts (i): `H` with costs, `W`, `T`, `(s, h)`. -/
noncomputable def dcutProblem : Problem where
  Inp := Σ X : DGraph, Finset (Fin X.n) × Finset (Fin X.n) × ℤ × ℤ
  Out := ℕ
  spec x := DCounts.cutCount x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  size x := x.1.len + 2 * x.1.n + intBits x.2.2.2.1 + intBits x.2.2.2.2

/-- The problem of cor:directed-counts (ii): `H` with costs, the kind (`true`: connected), `(s, h)`. -/
noncomputable def dfbProblem : Problem where
  Inp := DGraph × Bool × ℤ × ℤ
  Out := ℕ
  spec x := DCounts.fbCount x.1 x.2.1 x.2.2.1 x.2.2.2
  size x := x.1.len + 1 + intBits x.2.2.1 + intBits x.2.2.2

/-- The problem of cor:directed-counts (iii) for fixed `k`: `H` (its costs unused). -/
noncomputable def dcolProblem (k : ℕ) : Problem where
  Inp := DGraph
  Out := ℕ
  spec X := DCounts.colCount X k
  size X := X.len

/-- **cor:directed-counts** (cuts, connected feedback sets and acyclic colourings). Tier **T**
(stated, not to be proved in this model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `H` be a directed graph with `n ≥ 1` vertices and vertex costs, possibly with loops but
without parallel arcs, and let `G` be the simple graph underlying `H` without its loops. Each of the
following can be computed in polynomial space and time `2^{O(τ̂(n))}`. (i) For disjoint sets `W` and
`T` of vertices and all integers `s` and `h`, the number of sets `Y ⊆ V(H) ∖ (W ∪ T)` with `|Y| = s` and
`κ(Y) = h` such that `H - Y` has no directed path from a vertex of `W` to a vertex of `T`. (ii) For all
integers `s` and `h`, the number of sets `Y ⊆ V(H)` with `|Y| = s` and `κ(Y) = h` such that `H - Y` has
no directed cycle and `G[Y]` is connected and nonempty; the number of sets `Y ⊆ V(H)` with `|Y| = s`
and `κ(Y) = h` such that `H - Y` has no directed cycle and `Y` is an independent set of `G`. (iii) For
every fixed `k ≥ 1`, the number of maps `χ : V(H) → [k]` such that `H[χ⁻¹(i)]` has no directed cycle
for every `i ∈ [k]`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, the bound `2^{O(τ̂(n))}` for (i) on the inputs with
`n ≥ 1`, costs `≤ n^C`, `W, T` disjoint and the index range of `SHRange`, and for (ii) likewise;
for fixed `k ≥ 1`, the bound for (iii) on the inputs with `n ≥ 1` and all vertex costs `0`.

Deviations. (a) Space out of scope. (b) Index ranges. (c) Finite inputs: in (iii) the vertex costs of
the input `DGraph` are never read, so they are required to be `0` (otherwise the input size is not
bounded in terms of `n`). -/
def CorDirectedCounts (M : TimeModel) : Prop :=
  TandonHyp M →
    (∀ C : ℕ, 1 ≤ C →
      M.WithinExp dcutProblem
        {x | 1 ≤ x.1.n ∧ CostsBounded x.1.κ x.1.n C ∧ Disjoint x.2.1 x.2.2.1 ∧
          SHRange x.1.n C x.2.2.2.1 x.2.2.2.2}
        (fun x => tauHat x.1.n) ∧
      M.WithinExp dfbProblem
        {x | 1 ≤ x.1.n ∧ CostsBounded x.1.κ x.1.n C ∧ SHRange x.1.n C x.2.2.1 x.2.2.2}
        (fun x => tauHat x.1.n)) ∧
    ∀ k : ℕ, 1 ≤ k → M.WithinExp (dcolProblem k) {X | 1 ≤ X.n ∧ ∀ v, X.κ v = 0}
      (fun X => tauHat X.n)

/-! ## cor:directed-colourings -/

namespace DCol

variable {n : ℕ} (H : DiMultigraph n)

/-- `H°`: parallel arcs merged (loops kept). -/
def circ : Digraph (Fin n) := Digraph.mk' fun u v => decide ((u, v) ∈ H.arcs)

instance : DecidableRel (circ H).Adj := inferInstanceAs (DecidableRel (Digraph.mk' _).Adj)

/-- `m`, the number of arcs (with multiplicity). -/
def m : ℕ := H.arcs.length

open Classical in
/-- The number of acyclic `k`-colourings `χ : V(H) → Fin k` (no class induces a directed cycle). -/
noncomputable def acycCount (k : ℕ) : ℕ :=
  (Finset.univ.filter fun χ : Fin n → Fin k => ∀ i, AcyclicOn (circ H) {v | χ v = i}).card

open Classical in
/-- `A_H = Σ_π k(k-1)⋯(k-|π|+1)` over the partitions `π` of `V(H)` into sets that induce subgraphs
without directed cycles (the paper's definition, a polynomial in `k`). -/
noncomputable def AH : ℚ[X] :=
  ∑ π ∈ Finset.univ.filter (fun π : Part n => ∀ p ∈ π.parts, AcyclicOn (circ H) (↑p : Set (Fin n))),
    descPochhammer ℚ π.parts.card

open Classical in
/-- The dichromatic number: the least `k ≥ 1` with an acyclic `k`-colouring. -/
noncomputable def dichromatic : ℕ := sInf {k | 1 ≤ k ∧ acycCount H k ≠ 0}

open Classical in
/-- The number of partitions of `V(H)` into `i` sets each inducing a strongly connected subgraph. -/
noncomputable def strongPart (i : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Part n =>
    π.parts.card = i ∧ ∀ p ∈ π.parts, StrongOn (circ H) (↑p : Set (Fin n))).card

section idx
/-- `χ_v` (index `v`). -/
def ix (v : Fin n) : Fin (3 * n) := ⟨v, by omega⟩
/-- `a_v` (index `n + v`). -/
def ia (v : Fin n) : Fin (3 * n) := ⟨n + v, by omega⟩
/-- `γ_v` (index `2n + v`). -/
def ig (v : Fin n) : Fin (3 * n) := ⟨2 * n + v, by omega⟩
end idx

/-- **The instances `𝓘_{k,q}` (`weak = false`) and `𝓘_{k,q,p}` (`weak = true`)** of the proof of
cor:directed-colourings: colours `χ_v ∈ {0, …, k-1}`, `a_v ∈ {1, …, q}`, `γ_v ∈ {1, …, p}`
(`γ_v ∈ {1}` for `weak = false`); for every arc `(u, v)` of `H°` (loops included) the constraint on
`χ_u, χ_v, a_u, a_v` with value `0` if `χ_u = χ_v` and `a_u ≥ a_v`, `1` otherwise (`weak = false`),
respectively on `χ_u, χ_v, a_u, a_v, γ_u, γ_v` with value `0` if `χ_u = χ_v` and (`a_u > a_v` or
`γ_u ≠ γ_v`), `1` otherwise (`weak = true`). -/
def inst (weak : Bool) (k q p : ℕ) : OrderInst ℚ :=
  ⟨3 * n, fun x => if (x : ℕ) < n then (if k = 0 then 1 else 0) else 1,
    fun x => if (x : ℕ) < n then k - 1 else if (x : ℕ) < 2 * n then q else if weak then p else 1,
    [],
    (arcList (circ H)).map fun e =>
      if weak then
        ocOfLt {ix e.1, ix e.2, ia e.1, ia e.2, ig e.1, ig e.2} fun lt =>
          if eqOn lt (ix e.1) (ix e.2) && (lt (ia e.2) (ia e.1) || !eqOn lt (ig e.1) (ig e.2))
          then 0 else 1
      else
        ocOfLt {ix e.1, ix e.2, ia e.1, ia e.2} fun lt =>
          if eqOn lt (ix e.1) (ix e.2) && !lt (ia e.1) (ia e.2) then 0 else 1⟩

/-- The nodes `[n+1]`. -/
def nodes : Finset ℕ := Finset.Icc 1 (n + 1)

/-- **The post-processing of (i)**: `(-1)^n` times the value at `q = -1` of the polynomial of degree
`≤ n` with the values `Z(𝓘_{k,q})`, `q ∈ [n+1]` (Lagrange interpolation). -/
noncomputable def valA (k : ℕ) : ℚ :=
  (-1) ^ n * ∑ q ∈ nodes (n := n), lagAt (nodes (n := n)) q (-1) * (inst H false k q 1).Z

/-- **The post-processing of (iii)**: `N_i(k) = (-1)^i [p^i]` of the value at `q = -1`, with the
coefficient of `p^i` obtained by interpolation on `p ∈ [n+1]` (`Batch1.nu n`). -/
noncomputable def valN (i k : ℕ) : ℚ :=
  (-1) ^ i * ∑ p ∈ nodes (n := n), nu n i p *
    ∑ q ∈ nodes (n := n), lagAt (nodes (n := n)) q (-1) * (inst H true k q p).Z

end DCol

/-- **cor:directed-colourings**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: merge parallel arcs (`H°`); `Z(𝓘_{k,q}) = Σ_χ Ω̄_{D_χ}(q)`, a polynomial in `q` of
degree `≤ n` for fixed `k`, whose value at `q = -1` is `(-1)^n A_H(k)` by lem:reciprocity (i);
interpolation on `k ∈ [n+1]` gives `A_H`; for no loops the dichromatic number is the least `k ∈ [n]`
with `A_H(k) ≠ 0`. `Z(𝓘_{k,q,p}) = Σ_χ p^{k(D_χ)} Ω_{D_χ}(q)`; at `q = -1`, `(-1)^i [p^i]` is
`N_i(k) = Σ_π k(k-1)⋯(k-|π|+1)` over the partitions with every arc of `D_π` on a cycle and
`k(D_π) = i`, and the coefficient of `k^i` of `N_i` counts the strongly connected partitions into `i`
sets. The instances have `n0 ≤ 3n` variables, domains in `{0, …, n+1} ⊆ {0, …, n0^2}`,
`r ≤ min{m, n²}` constraints on at most `6` variables, `m0 = 0`; thm:tandon with `B = 6`, `C = 2`,
at most `(n+1)^3` calls.

Formal: there is `c` such that for every directed multigraph `H` with `n ≥ 1` vertices:
(i) `A_H` is the Lagrange interpolation at the nodes `k ∈ [n+1]` of `valA k`, and `A_H(k)` (the value
of the polynomial) is the number of acyclic `k`-colourings for every `k ≥ 1`;
(ii) if `H` has no loops, the dichromatic number is the least `k ∈ [n]` with `A_H(k) ≠ 0`;
(iii) for `i ∈ [n]`, the number of strongly connected partitions into `i` sets is
`Σ_{k ∈ [n+1]} ν_{i,k} valN i k`;
and every instance (`k, q, p ∈ [n+1]`, both kinds) is in the class of thm:tandon with `B = 6`, `C = 2`,
encoding `≤ n0^c`, `n0 = 3n`, `m0 = 0`, `r ≤ min{m, n²}`.

Deviations. (a) `𝓘_{k,q}` has the variables `γ_v` too, with domain `{1}` (they multiply `Z` by `1`),
so that both kinds have `n0 = 3n`. (b) Colours are `0, …, k-1` (the paper's `χ + 1` is the colouring). -/
def CorDirectedColouringsR : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ) (H : DiMultigraph n), 1 ≤ n →
    (DCol.AH H = Lagrange.interpolate (DCol.nodes (n := n)) (fun k : ℕ => (k : ℚ)) (DCol.valA H) ∧
      ∀ k : ℕ, 1 ≤ k → (DCol.AH H).eval (k : ℚ) = DCol.acycCount H k) ∧
    ((∀ v, (v, v) ∉ H.arcs) →
      DCol.dichromatic H = sInf {k | 1 ≤ k ∧ k ≤ n ∧ (DCol.AH H).eval (k : ℚ) ≠ 0}) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ n →
      (DCol.strongPart H i : ℚ) = ∑ k ∈ DCol.nodes (n := n), nu n i k * DCol.valN H i k) ∧
    ∀ (weak : Bool) (k q p : ℕ), k ∈ DCol.nodes (n := n) → q ∈ DCol.nodes (n := n) →
      p ∈ DCol.nodes (n := n) →
      (DCol.inst H weak k q p).InClass 6 2 ∧
      (DCol.inst H weak k q p).encLen ≤ (DCol.inst H weak k q p).n0 ^ c ∧
      (DCol.inst H weak k q p).n0 = 3 * n ∧ (DCol.inst H weak k q p).m0 = 0 ∧
      (DCol.inst H weak k q p).r ≤ min (DCol.m H) (n ^ 2)

/-- Binary length of a directed multigraph: `n` and the arc list. -/
def diLen {n : ℕ} (H : DiMultigraph n) : ℕ := n + 1 + H.arcs.length * (2 * Nat.size n + 2)

/-- The problem of cor:directed-colourings (i), coefficients: output the coefficient list of `A_H`. -/
noncomputable def ahProblem : Problem where
  Inp := Σ n : ℕ, DiMultigraph n
  Out := List ℚ
  spec x := PolyValues.coeffList (DCol.AH x.2)
  size x := diLen x.2

/-- The problem of cor:directed-colourings (i), values: `A_H(k)` for `k ≥ 1` (in binary). -/
noncomputable def ahValProblem : Problem where
  Inp := (Σ n : ℕ, DiMultigraph n) × ℕ
  Out := ℕ
  spec x := DCol.acycCount x.1.2 x.2
  size x := diLen x.1.2 + Nat.size x.2

/-- The problem of cor:directed-colourings (ii): the dichromatic number. -/
noncomputable def dichProblem : Problem where
  Inp := Σ n : ℕ, DiMultigraph n
  Out := ℕ
  spec x := DCol.dichromatic x.2
  size x := diLen x.2

/-- The problem of cor:directed-colourings (iii): `H` and `i`. -/
noncomputable def spartProblem : Problem where
  Inp := (Σ n : ℕ, DiMultigraph n) × ℕ
  Out := ℕ
  spec x := DCol.strongPart x.1.2 x.2
  size x := diLen x.1.2 + Nat.size x.2

/-- **cor:directed-colourings** (acyclic colourings and strongly connected partitions). Tier **T**
(stated, not to be proved in this model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `H` be a directed graph with `n ≥ 1` vertices and `m` arcs, possibly with loops and
parallel arcs. Each of the following can be computed in polynomial space and time `2^{O(τ(n+m))}`:
(i) the coefficients of `A_H`, and `A_H(k)` for every integer `k ≥ 1`; (ii) if `H` has no loops, the
dichromatic number of `H`; (iii) for every `i ∈ [n]`, the number of partitions of `V(H)` into `i` sets
each inducing a strongly connected subgraph of `H`."

Formal: `TandonHyp M →` the bound `2^{O(τ(n+m))}` for the coefficients of `A_H` (`n ≥ 1`), for the
dichromatic number (`n ≥ 1`, no loops) and for (iii) (`i ∈ [n]`); for the values `A_H(k)`, `k ≥ 1`,
the bound `2^{K(τ(n+m)+1)} (⌈log₂(k+1)⌉ + 1)^K`.

Deviations. (a) Space out of scope. (b) For `A_H(k)` the bound has a factor polynomial in the length
of `k`: `k` is arbitrary, and a machine must read it and write `A_H(k)`, of about `n log k` bits; the
paper obtains `A_H(k)` from the coefficients by evaluation, which takes this time. -/
def CorDirectedColourings (M : TimeModel) : Prop :=
  TandonHyp M →
    M.WithinExp ahProblem {x | 1 ≤ x.1} (fun x => tau (x.1 + DCol.m x.2)) ∧
    (∃ K : ℝ, 0 < K ∧ M.Within ahValProblem {x | 1 ≤ x.1.1 ∧ 1 ≤ x.2}
      (fun x => (2 : ℝ) ^ (K * (tau (x.1.1 + DCol.m x.1.2) + 1)) * ((Nat.size x.2 : ℝ) + 1) ^ K)) ∧
    M.WithinExp dichProblem {x | 1 ≤ x.1 ∧ ∀ v, (v, v) ∉ x.2.arcs}
      (fun x => tau (x.1 + DCol.m x.2)) ∧
    M.WithinExp spartProblem {x | 1 ≤ x.2 ∧ x.2 ≤ x.1.1} (fun x => tau (x.1.1 + DCol.m x.1.2))

/-! ## cor:directed-multiway-cuts -/

namespace DMW

variable (X : DGraph)

/-- `d = ⌈log₂ p⌉`. -/
def d (p : ℕ) : ℕ := Nat.clog 2 p

/-- The copy `H^{b,c}` has index `2b + c` among the `2d` copies. -/
def cidx {dd : ℕ} (b : Fin dd) (c : Bool) : Fin (2 * dd) := ⟨2 * b + bn c, by
  have := b.isLt; unfold bn; split <;> omega⟩

/-- The copy in `H^{b,c}` of the `i`-th terminal `t_i` belongs to `W'` (`side = true`: `i_b = c`) or
to `T'` (`side = false`: `i_b = 1 - c`); `i_b` is the binary digit `b` of `i` (`Nat.testBit`). -/
def termSet (T : List (Fin X.n)) (side : Bool) : Finset (Fin (2 * d T.length * X.n)) :=
  Finset.univ.filter fun a =>
    let ci := (finProdFinEquiv.symm a).1
    let v := (finProdFinEquiv.symm a).2
    ∃ i : Fin T.length, T.get i = v ∧
      (Nat.testBit i ((ci : ℕ) / 2) = ((ci : ℕ) % 2 == 1)) = side

/-- **The data of the proof of cor:directed-multiway-cuts**: `H'`, the disjoint union of the `2d`
copies `H^{b,c}`; the variables `x_v, x'_v` of the proof of cor:directed-counts (i) with the pair
clauses and `x_v ∨ x_v` for `v ∈ T`; every copy of `v` has the variable `x_v`; thm:directed (v) with
`W'` and `T'`; `r` arbitrary (unused). -/
def base (T : List (Fin X.n)) (r : Fin (2 * d T.length * X.n)) : DirData 0 :=
  ⟨cd0 ⟨X.n + X.n, []⟩ (DCounts.pairClauses X ++ DCounts.keepClauses X T.toFinset),
    2 * d T.length * X.n, copies (2 * d T.length) X.H, inferInstance,
    fun a => DCounts.vx X (finProdFinEquiv.symm a).2, r, termSet X T true, termSet X T false⟩

/-- With lem:size-cost: `W = {x'_v}`, `θ = 1`, the costs `κ_v`. -/
def inst (T : List (Fin X.n)) (r : Fin (2 * d T.length * X.n)) (j j' : ℕ) : DirData 0 :=
  scDir (base X T r) (DCounts.vx' X) true X.κ j j'

open Classical in
/-- The number of sets `Y ⊆ V(H) ∖ T` with `|Y| = s`, `κ(Y) = h` such that `H - Y` has no directed path
from a vertex of `T` to another vertex of `T`. -/
noncomputable def count (T : List (Fin X.n)) (s h : ℤ) : ℕ :=
  (Finset.univ.filter fun Y : Finset (Fin X.n) =>
    (∀ v ∈ T, v ∉ Y) ∧ (Y.card : ℤ) = s ∧ (costOf X.κ Y : ℤ) = h ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ ReachIn X.H (↑Yᶜ : Set (Fin X.n)) u v).card

end DMW

/-- **cor:directed-multiway-cuts**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: with `T = {t_0, …, t_{p-1}}` and `d = ⌈log p⌉`, `H'` is the disjoint union of the `2d`
copies `H^{b,c}`, `W'` and `T'` the copies in `H^{b,c}` of the `t_i` with `i_b = c` and with
`i_b = 1 - c`; the variables `x_v, x'_v`, their clauses and lem:size-cost as in cor:directed-counts
(i) with `T` for `W ∪ T`; every copy of `v` has the variable `x_v`; thm:directed (v) with `t = 0` on
`H'`, `W'`, `T'`. A directed path stays in one copy, distinct terminals differ in a digit, so the
property is the one of the statement; `S ≤ (3 + 2d) n`, and the first bound of thm:directed applies.

Formal: for fixed `C ≥ 1` there is `c` such that for every `H` with costs `≤ n^C`, every list `T` of
`p ≥ 2` vertices without repetitions (the terminals `t_i = T[i]`) and every (unused) root `r` of `H'`:
the count is the constant coefficient of `Σ γ P_{(v)}` of `DMW.inst T r j j'` (lem:size-cost with
`N = n`); for `j, j'` in range the instance satisfies the hypotheses of `ThmDirectedR` with `B = 1`
and `S ≤ (3 + 2d) n`.

Deviations. (a) Root universally quantified (unused). (b) `T` is a list without repetitions; its order
numbers the terminals. -/
def CorDirectedMultiwayCutsR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ (X : DGraph) (T : List (Fin X.n))
    (r : Fin (2 * DMW.d T.length * X.n)), CostsBounded X.κ X.n C → T.Nodup → 2 ≤ T.length →
    (∀ s h : ℤ, (DMW.count X T s h : ℚ) =
      MvPolynomial.constantCoeff (scSum X.n C s h (DMW.inst X T r) .separated)) ∧
    ∀ j j' : ℕ, SCRange X.n C j j' →
      DirOk 1 c (DMW.inst X T r j j') ∧
      (DMW.inst X T r j j').S ≤ (3 + 2 * DMW.d T.length) * X.n

/-- **cor:directed-multiway-cuts**, exponent arithmetic. Tier **M**. Does not depend on
`TandonHyp`.

Paper: the first bound of thm:directed with `S ≤ (3 + 2d) n` gives `2^{O(τ̂(n⌈log p⌉))}`; "This time is
`2^{O(τ̂(n))}` for fixed `p`, and `2^{o(n)}` if `log p = o(√log n/(log log n)²)`."

Formal: (a) `τ̂((3+2d) n) ≤ K (τ̂(n d) + 1)` for all `n, d ≥ 1`; (b) for fixed `d ≥ 1`,
`τ̂(n d) ≤ K_d (τ̂(n) + 1)`; (c) for every `ε > 0` there are `δ > 0` and `N0` such that for `n ≥ N0`
and `2 ≤ p ≤ n` with `log₂ p ≤ δ √(log₂ n)/(log₂ log₂ n)²`, `τ̂(n ⌈log₂ p⌉) ≤ ε n` (so a bound
`2^{K τ̂(n⌈log p⌉)}` is `2^{o(n)}` along every such family of `p`).

Deviations. (a) The `o(·)` hypothesis is read uniformly (`δ` for `ε`), the standard meaning for a
family `p = p(n)`. (b) `log` is `log₂`; `⌈log p⌉ = Nat.clog 2 p`. -/
def CorDirectedMultiwayCutsExpM : Prop :=
  (∃ K : ℝ, 0 < K ∧ ∀ n d : ℕ, 1 ≤ n → 1 ≤ d →
    tauHat ((3 + 2 * d) * n) ≤ K * (tauHat (n * d) + 1)) ∧
  (∀ d : ℕ, 1 ≤ d → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, tauHat (n * d) ≤ K * (tauHat n + 1)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ n p : ℕ, N0 ≤ n → 2 ≤ p → p ≤ n →
    Real.logb 2 p ≤ δ * Real.sqrt (Real.logb 2 n) / (Real.logb 2 (Real.logb 2 n)) ^ 2 →
    tauHat (n * Nat.clog 2 p) ≤ ε * n)

/-- The problem of cor:directed-multiway-cuts: `H` with costs, the terminals, `(s, h)`. -/
noncomputable def dmwProblem : Problem where
  Inp := Σ X : DGraph, List (Fin X.n) × ℤ × ℤ
  Out := ℕ
  spec x := DMW.count x.1 x.2.1 x.2.2.1 x.2.2.2
  size x := x.1.len + vertsLen x.2.1 + intBits x.2.2.1 + intBits x.2.2.2

/-- **cor:directed-multiway-cuts**. Tier **T** (stated, not to be proved in this model). **Depends on
`TandonHyp`** (taken as a hypothesis).

Paper: "Let `H` be a directed graph with `n` vertices and vertex costs, possibly with loops but
without parallel arcs, and let `T` be a set of `p ≥ 2` vertices. For all integers `s` and `h`, the
number of sets `Y ⊆ V(H) ∖ T` with `|Y| = s` and `κ(Y) = h` such that `H - Y` has no directed path from
a vertex of `T` to another vertex of `T` can be computed in polynomial space and time
`2^{O(τ̂(n⌈log p⌉))}`. This time is `2^{O(τ̂(n))}` for fixed `p`, and `2^{o(n)}` if
`log p = o(√log n/(log log n)²)`."

Formal: `TandonHyp M →` for fixed `C ≥ 1`, the bound `2^{O(τ̂(n⌈log₂ p⌉))}` on the inputs with costs
`≤ n^C`, `T` without repetitions, `|T| ≥ 2`, and the index range of `SHRange`. The last sentence is
`CorDirectedMultiwayCutsExpM` (b), (c).

Deviations. (a) Space out of scope. (b) Index range. -/
def CorDirectedMultiwayCuts (M : TimeModel) : Prop :=
  TandonHyp M → ∀ C : ℕ, 1 ≤ C →
    M.WithinExp dmwProblem
      {x | CostsBounded x.1.κ x.1.n C ∧ x.2.1.Nodup ∧ 2 ≤ x.2.1.length ∧
        SHRange x.1.n C x.2.2.1 x.2.2.2}
      (fun x => tauHat (x.1.n * Nat.clog 2 x.2.1.length))

/-! ## cor:modes -/

/-- The data of cor:modes: `n` events, event `e` with the modes `Fin (km e)` (nonempty: a
hypothesis), `b` bits, the precedences `A` (pairs of pairs `(e, μ)`), the restrictions `Rs` and the
clauses `K` on the *atoms* `Fin (N + b)` (atom `i < N` is the indicator `1[σ(e) = μ]` of the `i`-th
pair `(e, μ)` in the order of `finSigmaFinEquiv`, atom `N + i` is bit `i`), and costs `κ_{e,μ}`. -/
structure ModeData where
  /-- Number of events. -/
  n : ℕ
  /-- Numbers of modes. -/
  km : Fin n → ℕ
  /-- Number of bits. -/
  b : ℕ
  /-- The precedences `((e, μ), (e', μ'))`. -/
  A : List ((Σ e : Fin n, Fin (km e)) × (Σ e : Fin n, Fin (km e)))
  /-- The restrictions: rational-valued functions of atoms (scope and table). -/
  Rs : List (BoolConstraint ((∑ e, km e) + b) ℚ)
  /-- The clauses `𝒦` on the atoms. -/
  K : List (Clause ((∑ e, km e) + b))
  /-- Costs `κ_{e,μ}`. -/
  κ : (Σ e : Fin n, Fin (km e)) → ℕ

namespace ModeData

variable (Md : ModeData)

/-- `N = Σ_e |M_e|`. -/
abbrev N : ℕ := ∑ e, Md.km e

/-- The flat index of a pair `(e, μ)`. -/
def flat (p : Σ e : Fin Md.n, Fin (Md.km e)) : Fin Md.N := finSigmaFinEquiv p

/-- A selection: a mode per event and the bits. -/
abbrev Sel := ((e : Fin Md.n) → Fin (Md.km e)) × (Fin Md.b → Bool)

/-- The atoms at a selection. -/
def atoms (σ : Md.Sel) : Fin (Md.N + Md.b) → Bool :=
  Fin.addCases (fun i => decide (σ.1 (finSigmaFinEquiv.symm i).1 = (finSigmaFinEquiv.symm i).2)) σ.2

/-- `wt(σ)`: the product of the restrictions if every clause of `𝒦` holds, `0` otherwise. -/
def wt (σ : Md.Sel) : ℚ :=
  (if ∀ cl ∈ Md.K, cl.holds (Md.atoms σ) then 1 else 0) *
    (Md.Rs.map fun R => R.f fun x => Md.atoms σ x).prod

/-- `κ(σ) = Σ_e κ_{e,σ(e)}`. -/
def cost (σ : Md.Sel) : ℕ := ∑ e, Md.κ ⟨e, σ.1 e⟩

/-- `π` (a bijection `E → {0, …, n-1}`) is compatible with `σ`: `e` comes strictly before `e'` for
every active precedence. -/
def Compatible (σ : Md.Sel) (π : Fin Md.n → Fin Md.n) : Prop :=
  Function.Bijective π ∧ ∀ pr ∈ Md.A, σ.1 pr.1.1 = pr.1.2 → σ.1 pr.2.1 = pr.2.2 → π pr.1.1 < π pr.2.1

open Classical in
/-- The number of linear orders compatible with `σ`. -/
noncomputable def numOrders (σ : Md.Sel) : ℕ :=
  (Finset.univ.filter fun π : Fin Md.n → Fin Md.n => Md.Compatible σ π).card

open Classical in
/-- (a): the sum of `wt(σ)` over the selections with `κ(σ) = h` that have a compatible linear order. -/
noncomputable def sumA (h : ℤ) : ℚ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Md.Sel => (Md.cost σ : ℤ) = h ∧ ∃ π, Md.Compatible σ π), Md.wt σ

open Classical in
/-- (b): the sum of `wt(σ)` times the number of compatible linear orders, over the selections with
`κ(σ) = h`. -/
noncomputable def sumB (h : ℤ) : ℚ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Md.Sel => (Md.cost σ : ℤ) = h), Md.wt σ * Md.numOrders σ

/-- Binary length of the restrictions and clauses (the encoding the paper bounds). -/
def rkLen : ℕ := (Md.Rs.map boolConsLen).sum + Md.K.length * (2 * Nat.size (Md.N + Md.b) + 4)

/-- A binary encoding length of all the data. -/
def len : ℕ :=
  Md.n + Md.b + 1 + ∑ e, (Nat.size (Md.km e) + 1) + Md.A.length * (4 * Nat.size (Md.N + 1) + 4) +
    Md.rkLen + ∑ p, (Nat.size (Md.κ p) + 1)

section vars
/-- The variable `x_{e,μ}` (index of the pair). -/
def vx (i : Fin Md.N) : Fin (Md.N + Md.b + Md.N + Md.Rs.length) :=
  Fin.castAdd Md.Rs.length (Fin.castAdd Md.N (Fin.castAdd Md.b i))
/-- The variable `y_{e,j}` (index `N + b +` index of the pair `(e, j)`). -/
def vy (i : Fin Md.N) : Fin (Md.N + Md.b + Md.N + Md.Rs.length) :=
  Fin.castAdd Md.Rs.length (Fin.natAdd (Md.N + Md.b) i)
/-- The padding variable `z_i` (index `2N + b + i`), one for each restriction. -/
def vz (i : Fin Md.Rs.length) : Fin (Md.N + Md.b + Md.N + Md.Rs.length) :=
  Fin.natAdd (Md.N + Md.b + Md.N) i
/-- `x_{e,μ}` for the pair `(e, μ)`. -/
def px (e : Fin Md.n) (μ : Fin (Md.km e)) : Fin (Md.N + Md.b + Md.N + Md.Rs.length) :=
  Md.vx (Md.flat ⟨e, μ⟩)
/-- `y_{e,j}` for the pair `(e, j)`. -/
def py (e : Fin Md.n) (j : Fin (Md.km e)) : Fin (Md.N + Md.b + Md.N + Md.Rs.length) :=
  Md.vy (Md.flat ⟨e, j⟩)
/-- The predecessor `j - 1` of a mode index `j ≥ 1`. -/
def pred {k : ℕ} (j : Fin k) : Fin k := ⟨j - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
end vars

/-- The clauses of the proof: `¬x_{e,μ} ∨ ¬x_{e,μ'}` (`μ < μ'`), `¬x_{e,μ_j} ∨ y_{e,j}`,
`¬y_{e,j-1} ∨ y_{e,j}` (`j ≥ 2`), `¬y_{e,1} ∨ x_{e,μ_1}`, `y_{e,k} ∨ y_{e,k}` (modes numbered
`0, …, k-1` here), the clauses of `𝒦` on the atoms (`x_{e,μ}` and the bits), and the padding clauses
`z_i ∨ z_i` (deviation: one padding variable per restriction, forced to `1`, so that `S ≥ r`). -/
def clauses : List (Clause (Md.N + Md.b + Md.N + Md.Rs.length)) :=
  ((List.finRange Md.n).flatMap fun e =>
    ((List.finRange (Md.km e)).flatMap fun μ => ((List.finRange (Md.km e)).filter (μ < ·)).map
      fun μ' => (⟨Md.px e μ, false, Md.px e μ', false⟩ : Clause _)) ++
    (List.finRange (Md.km e)).flatMap fun j : Fin (Md.km e) =>
      [⟨Md.px e j, false, Md.py e j, true⟩] ++
      (if (j : ℕ) ≠ 0 then [⟨Md.py e (pred j), false, Md.py e j, true⟩] else []) ++
      (if (j : ℕ) = 0 then [⟨Md.py e j, false, Md.px e j, true⟩] else []) ++
      (if (j : ℕ) + 1 = Md.km e then [⟨Md.py e j, true, Md.py e j, true⟩] else [])) ++
  Md.K.map (fun cl => liftCl Md.Rs.length (liftCl Md.N cl)) ++
  (List.finRange Md.Rs.length).map fun i => (⟨Md.vz i, true, Md.vz i, true⟩ : Clause _)

/-- The constraints of the proof: for `j ≥ 2` (here `j ≥ 1`) the constraint on `y_{e,j-1}, y_{e,j},
x_{e,μ_j}` with value `0` if `y_{e,j} = 1` and `y_{e,j-1} = x_{e,μ_j} = 0`, and `1` otherwise; the
restrictions on the atoms. -/
def cons : List (BoolConstraint (Md.N + Md.b + Md.N + Md.Rs.length) ℚ) :=
  ((List.finRange Md.n).flatMap fun e =>
    ((List.finRange (Md.km e)).filter fun j : Fin (Md.km e) => (j : ℕ) ≠ 0).map fun j =>
      bcOf {Md.py e (pred j), Md.py e j, Md.px e j} fun φ =>
        if φ (Md.py e j) && !φ (Md.py e (pred j)) && !φ (Md.px e j) then 0 else 1) ++
  Md.Rs.map fun R => liftC Md.Rs.length (liftC Md.N R)

/-- The directed graph `H` on the pairs (flat indices): an arc for every precedence. -/
def prec : Digraph (Fin Md.N) :=
  Digraph.mk' fun u v => decide ((u, v) ∈ Md.A.map fun pr => (Md.flat pr.1, Md.flat pr.2))

instance : DecidableRel Md.prec.Adj := inferInstanceAs (DecidableRel (Digraph.mk' _).Adj)

/-- **The data of the proof of cor:modes** for thm:directed (i) with `t = 0`: the variables
`x_{e,μ}`, the bits, `y_{e,j}` and the padding `z_i`, the clauses and constraints above, `H = prec` with the variables
`x_{e,μ}`; `r` arbitrary (unused). -/
def base (r : Fin Md.N) : DirData 0 :=
  ⟨cd0 ⟨Md.N + Md.b + Md.N + Md.Rs.length, Md.cons⟩ Md.clauses, Md.N, Md.prec, inferInstance, Md.vx, r,
    ∅, ∅⟩

/-- With lem:size-cost: `W = {x_{e,μ}}`, `θ = 1`, the costs `κ_{e,μ}`. -/
def inst (r : Fin Md.N) (j j' : ℕ) : DirData 0 :=
  scDir (Md.base r) Md.vx true (fun i => Md.κ (finSigmaFinEquiv.symm i)) j j'

/-- **The values `F_h(q)`** of (b): the proof of thm:directed (i) (the instance `Dir.inst` of
`ThmDirectedR` at the grid point `qq = q`) applied to the instances of lem:size-cost, combined with
`γ^{n,h}_{j,j'}` (`N` and `C` of the statement). -/
noncomputable def Fh (C : ℕ) (r : Fin Md.N) (h : ℤ) (q : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 (Md.N + 1), ∑ j' ∈ Finset.Icc 1 (Md.N ^ (C + 1) + 1),
    gamma Md.N C Md.n h j j' * (Dir.inst (Md.inst r j j') .acyclic (fun i => i.elim0) 0 q).Z

end ModeData

/-- **cor:modes**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof (technical report; journal table `tab:enc-directed`): variables `x_{e,μ}`, the bits,
`y_{e,1}, …, y_{e,k}`; the clauses `¬x_{e,μ} ∨ ¬x_{e,μ'}`, `¬x_{e,μ_j} ∨ y_{e,j}`, `¬y_{e,j-1} ∨ y_{e,j}`,
`¬y_{e,1} ∨ x_{e,μ_1}`, `y_{e,k} ∨ y_{e,k}`, the constraints on `y_{e,j-1}, y_{e,j}, x_{e,μ_j}`, the
restrictions and the clauses of `𝒦`: the assignments with nonzero product are the selections. `H` on
the pairs with the precedences as arcs; `D_φ` has the vertices `(e, σ(e))` and the active
precedences. (a) is `P_Π` of thm:directed (i), refined by cost by lem:size-cost with `W = {x_{e,μ}}`,
`θ = 1`, the costs and `N`; `S ≤ 7N + b + Br` (see deviation (e)). (b): the values `F_h(q)`, `q ∈ {0, …, N}`, of the proof
of (i) on the instances of lem:size-cost, and `(b) = (-1)^n Σ_{i=0}^n (-1)^{n-i} C(n,i) F_h(i)`.

Formal: for fixed `B, C ≥ 1` and `c₀` there is `c` such that for all data with `n ≥ 1`, nonempty mode
sets, restrictions on at most `B` atoms, costs `≤ N^C`, `rkLen ≤ (N + b + r)^{c₀}`, every (unused)
root `r'` and every integer `h`:
(a) `sumA h` is the constant coefficient of `Σ_{j,j'} γ^{n,h}_{j,j'} P_{(i)}(inst r' j j')`
(lem:size-cost with `N`, size `s = n`);
(b) `sumB h = (-1)^n Σ_{i=0}^n (-1)^{n-i} C(n,i) F_h(i)`;
and for `j, j'` in range `inst r' j j'` satisfies the hypotheses of `ThmDirectedR` with `B' = max B 3`
and `S ≤ 7N + b + (B+1)r`.

Deviations. (a) Modes of `e` are `Fin (km e)` (`μ_j` is `j`, numbered from `0`). (b) The size
refinement of lem:size-cost is read at `s = n` (every selection selects exactly `n` pairs; the paper
refines by cost only). (c) Root universally quantified (unused). (d) `n ≥ 1`. (e) Fix of the paper's proof (to be matched
in the paper): `r` padding Boolean variables `z_1, …, z_r`, each with the clause `z_i ∨ z_i` (factor
`1`, so `P_Π` is unchanged), so `|X| = 2N + b + r` and `S ≤ 7N + b + (B+1)r`. Without them a
restriction with empty scope adds to the encoding length but not to `S`, and the encoding bound of
thm:directed fails. -/
def CorModesR : Prop :=
  ∀ B C c₀ : ℕ, 1 ≤ B → 1 ≤ C → ∃ c : ℕ, ∀ (Md : ModeData) (r : Fin Md.N), 1 ≤ Md.n →
    (∀ e, 1 ≤ Md.km e) → (∀ R ∈ Md.Rs, R.scope.card ≤ B) → (∀ p, Md.κ p ≤ Md.N ^ C) →
    Md.rkLen ≤ (Md.N + Md.b + Md.Rs.length) ^ c₀ →
    (∀ h : ℤ, Md.sumA h =
      MvPolynomial.constantCoeff (scSum Md.N C Md.n h (Md.inst r) .acyclic)) ∧
    (∀ h : ℤ, Md.sumB h = (-1 : ℚ) ^ Md.n * ∑ i ∈ Finset.range (Md.n + 1),
      (-1 : ℚ) ^ (Md.n - i) * (Md.n.choose i : ℚ) * Md.Fh C r h i) ∧
    ∀ j j' : ℕ, SCRange Md.N C j j' →
      DirOk (max B 3) c (Md.inst r j j') ∧
      (Md.inst r j j').S ≤ 7 * Md.N + Md.b + (B + 1) * Md.Rs.length

/-- The problems of cor:modes: the data and `h`; (a) for `part = false`, (b) for `part = true`. -/
noncomputable def modesProblem (part : Bool) : Problem where
  Inp := ModeData × ℤ
  Out := ℚ
  spec x := if part then x.1.sumB x.2 else x.1.sumA x.2
  size x := x.1.len + intBits x.2

/-- **cor:modes** (mode selections with conditional precedences). Tier **T** (stated, not to be
proved in this model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `B ≥ 1` and `C ≥ 1` be fixed. Let `E`, the sets `M_e`, `N` and `b` bits be as above, let
`A` be a set of precedences, let `ℛ` be a set of `r` restrictions, each a rational-valued function of
at most `B` of the indicators `1[σ(e) = μ]` and the bits, and let `𝒦` be a set of clauses on these
indicators and bits. Let `wt(σ) = Π_{R ∈ ℛ} R(σ)` if `σ` satisfies every clause of `𝒦`, and
`wt(σ) = 0` otherwise. Let every pair `(e, μ)` with `μ ∈ M_e` have a cost `κ_{e,μ} ∈ {0, …, N^C}`, and
let `κ(σ) = Σ_{e ∈ E} κ_{e,σ(e)}`. If `ℛ` and `𝒦` together have a binary encoding of length
`(N+b+r)^{O(1)}`, then, for every integer `h`, the following can be computed in polynomial space and
time `2^{O(τ̂(N+b+r))}`: (a) the sum of `wt(σ)` over the selections `σ` with `κ(σ) = h` that have a
compatible linear order; (b) the sum of `wt(σ)` times the number of linear orders of `E` compatible
with `σ`, over the selections `σ` with `κ(σ) = h`."

Formal: `TandonHyp M →` for fixed `B, C ≥ 1` and `c₀`, the bound `2^{O(τ̂(N+b+r))}` for (a) and (b) on
the inputs with nonempty mode sets, restrictions on at most `B` atoms, costs `≤ N^C`,
`rkLen ≤ (N+b+r)^{c₀}`, `A` without repetitions, and `0 ≤ h ≤ n N^C`.

Deviations. (a) Space out of scope. (b) `A` without repetitions (a set; otherwise the input is not
bounded). (c) Index range of `h`. -/
def CorModes (M : TimeModel) : Prop :=
  TandonHyp M → ∀ B C c₀ : ℕ, 1 ≤ B → 1 ≤ C → ∀ part : Bool,
    M.WithinExp (modesProblem part)
      {x | (∀ e, 1 ≤ x.1.km e) ∧ (∀ R ∈ x.1.Rs, R.scope.card ≤ B) ∧ (∀ p, x.1.κ p ≤ x.1.N ^ C) ∧
        x.1.rkLen ≤ (x.1.N + x.1.b + x.1.Rs.length) ^ c₀ ∧ x.1.A.Nodup ∧
        0 ≤ x.2 ∧ x.2 ≤ (x.1.n : ℤ) * (x.1.N : ℤ) ^ C}
      (fun x => tauHat (x.1.N + x.1.b + x.1.Rs.length))

/-! ## thm:arc-sets -/

/-- The data of thm:arc-sets: `n` vertices, a list `E` of arcs (loops and parallel arcs allowed), arc
costs, a vertex `r` (so `n ≥ 1`) and sets `W, T`. -/
structure ArcData where
  /-- Number of vertices. -/
  n : ℕ
  /-- The arcs. -/
  E : List (Fin n × Fin n)
  /-- Arc costs. -/
  κ : Fin E.length → ℕ
  /-- The root. -/
  r : Fin n
  /-- The set `W`. -/
  W : Finset (Fin n)
  /-- The set `T`. -/
  T : Finset (Fin n)

/-- The four properties of thm:arc-sets. -/
inductive ArcProp
  | acyclic
  | strong
  | rooted
  | separated
  deriving DecidableEq

namespace ArcData

variable (Ad : ArcData)

/-- `m`. -/
def m : ℕ := Ad.E.length

/-- The spanning subgraph `(V(H), A)` (parallel arcs of `A` merged; this changes no property). -/
def sub (A : Finset (Fin Ad.m)) : Digraph (Fin Ad.n) := ⟨fun u v => ∃ e ∈ A, Ad.E.get e = (u, v)⟩

/-- The property of `(V(H), A)`. -/
def Holds : ArcProp → Finset (Fin Ad.m) → Prop
  | .acyclic, A => AcyclicOn (Ad.sub A) Set.univ
  | .strong, A => StrongOn (Ad.sub A) Set.univ
  | .rooted, A => RootedOn (Ad.sub A) Set.univ Ad.r
  | .separated, A => SeparatedOn (Ad.sub A) Set.univ Ad.W Ad.T

open Classical in
/-- The number of sets `A ⊆ E` with `|A| = s`, `κ(A) = h` and the property. -/
noncomputable def count (pr : ArcProp) (s h : ℤ) : ℕ :=
  (Finset.univ.filter fun A : Finset (Fin Ad.m) =>
    (A.card : ℤ) = s ∧ (costOf Ad.κ A : ℤ) = h ∧ Ad.Holds pr A).card

/-- `H'`: vertices `V(H) ∪ E` (`v < n` a vertex, `n + e` the arc `e`); every arc `e` from `u` to `v`
gives the arcs `u → e` and `e → v`. -/
def sdiv : Digraph (Fin (Ad.n + Ad.m)) :=
  Digraph.mk' fun a b => decide (∃ e : Fin Ad.m,
    (a = Fin.castAdd Ad.m (Ad.E.get e).1 ∧ b = Fin.natAdd Ad.n e) ∨
      (a = Fin.natAdd Ad.n e ∧ b = Fin.castAdd Ad.m (Ad.E.get e).2))

instance : DecidableRel Ad.sdiv.Adj := inferInstanceAs (DecidableRel (Digraph.mk' _).Adj)

/-- **The data of the proof of thm:arc-sets**: a variable `x_v` for every vertex of `H'` (index of the
vertex), the clause `x_v ∨ x_v` for `v ∈ V(H)`, no other constraints, `H'`, the root `r`, and `W`, `T`
(as vertices of `H'`). -/
def base : DirData 0 :=
  ⟨cd0 ⟨Ad.n + Ad.m, []⟩ ((List.finRange Ad.n).map fun v =>
      ⟨Fin.castAdd Ad.m v, true, Fin.castAdd Ad.m v, true⟩),
    Ad.n + Ad.m, Ad.sdiv, inferInstance, id, Fin.castAdd Ad.m Ad.r,
    Ad.W.map (Fin.castAddEmb Ad.m), Ad.T.map (Fin.castAddEmb Ad.m)⟩

/-- With lem:size-cost: `W = {x_e : e ∈ E}`, `θ = 1`, the costs `κ_e`. -/
def inst (j j' : ℕ) : DirData 0 := scDir Ad.base (Fin.natAdd Ad.n) true Ad.κ j j'

/-- The property of thm:directed used for each property. -/
def dirProp : ArcProp → DirProp
  | .acyclic => .acyclic
  | .strong => .strong
  | .rooted => .rooted
  | .separated => .separated

/-- A binary encoding length: `n`, the arc list, the costs, `r`, `W`, `T`. -/
def len : ℕ :=
  Ad.n + 1 + Ad.m * (2 * Nat.size Ad.n + 2) + ∑ e, (Nat.size (Ad.κ e) + 1) + Nat.size Ad.n + 2 * Ad.n

end ArcData

/-- **thm:arc-sets**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: `H'` (every arc subdivided by a vertex `e`), a variable `x_v` for every vertex of
`H'`, clauses `x_v ∨ x_v` for `v ∈ V(H)`, thm:directed with `t = 0` on `H'`, lem:size-cost for
`{x_e : e ∈ E}`, `θ = 1`, the costs `κ_e` and `N = n + m`; `D_φ` is `(V(H), A)` with the arcs of `A`
subdivided, which has the same cycles and the same reachability on `V(H)`. `|X| = n_{H'} = n + m`,
`|𝒞_∨| = n`, `m_{H'} = 2m`; the second bound of thm:directed is `2^{O(τ(n+m))}`.

Formal: for fixed `C ≥ 1` there is `c` such that for all data with `m ≤ n^C` and costs `≤ n^C`, every
property and all integers `s, h`: the count is the constant coefficient of `Σ γ P_Π` of
`ArcData.inst j j'` (lem:size-cost with `N = n + m`) for the corresponding property `Π` of
thm:directed; and for `j, j'` in range the instance satisfies the hypotheses of `ThmDirectedR` with
`B = 1`, has no graphs `G_i` (`m = 0`), `n` clauses, `m_{H'} = 2m` and `S ≤ 3(n + m)`.

Deviations: none beyond the common ones. -/
def ThmArcSetsR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ c : ℕ, ∀ Ad : ArcData, Ad.m ≤ Ad.n ^ C → (∀ e, Ad.κ e ≤ Ad.n ^ C) →
    (∀ (pr : ArcProp) (s h : ℤ), (Ad.count pr s h : ℚ) =
      MvPolynomial.constantCoeff (scSum (Ad.n + Ad.m) C s h Ad.inst (ArcData.dirProp pr))) ∧
    ∀ j j' : ℕ, SCRange (Ad.n + Ad.m) C j j' →
      DirOk 1 c (Ad.inst j j') ∧ (Ad.inst j j').D.clauses.length = Ad.n ∧
      (Ad.inst j j').D.m = 0 ∧ (Ad.inst j j').mH = 2 * Ad.m ∧ (Ad.inst j j').S ≤ 3 * (Ad.n + Ad.m)

/-- The problem of thm:arc-sets for a property: the data and `(s, h)`. -/
noncomputable def arcProblem (pr : ArcProp) : Problem where
  Inp := ArcData × ℤ × ℤ
  Out := ℕ
  spec x := x.1.count pr x.2.1 x.2.2
  size x := x.1.len + intBits x.2.1 + intBits x.2.2

/-- **thm:arc-sets** (acyclic, strongly connected, rooted and separating arc sets). Tier **T**
(stated, not to be proved in this model). **Depends on `TandonHyp`** (taken as a hypothesis).

Paper: "Let `C` be the constant of the arc costs, and let `H` be a directed graph with `n ≥ 1`
vertices, arc costs and a list `E` of `m ≤ n^C` arcs, loops and parallel arcs allowed. Let `r` be a
vertex, and let `W, T ⊆ V(H)`. For all integers `s` and `h` and each of the following properties, the
number of sets `A ⊆ E` with `|A| = s` and `κ(A) = h` that have the property can be computed in
polynomial space and time `2^{O(τ(n+m))}`: (i) `(V(H), A)` has no directed cycle; (ii) `(V(H), A)` is
strongly connected; (iii) every vertex is reachable from `r` in `(V(H), A)`; (iv) no vertex of `T` is
reachable from a vertex of `W` in `(V(H), A)`."

Formal: `TandonHyp M →` for every property and fixed `C ≥ 1`, the bound on the inputs with
`m ≤ n^C`, costs `≤ n^C`, `0 ≤ s ≤ m` and `0 ≤ h ≤ m n^C`.

Deviations. (a) Space out of scope. (b) Index range. -/
def ThmArcSets (M : TimeModel) : Prop :=
  TandonHyp M → ∀ (pr : ArcProp) (C : ℕ), 1 ≤ C →
    M.WithinExp (arcProblem pr)
      {x | x.1.m ≤ x.1.n ^ C ∧ (∀ e, x.1.κ e ≤ x.1.n ^ C) ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ x.1.m ∧
        0 ≤ x.2.2 ∧ x.2.2 ≤ (x.1.m : ℤ) * (x.1.n : ℤ) ^ C}
      (fun x => tau (x.1.n + x.1.m))

end PaperII.Batch4
