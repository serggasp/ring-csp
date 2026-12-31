/-
Ring CSP paper, Lean specification: the last row of `tab:further` (least total cost of a proper list
edge colouring of a loopless multigraph, by the reduction of
[Zamir](https://hexagonmath.org/2612.00667v1) to `k`-Set Cover with `k = 3` and `thm:setcover`),
with time and space (statement only, no proof).

## What the paper says

The last row of `tab:further`: the least total cost `Σ_e cost(e, c_e)` of a proper list edge
colouring `(c_e)_e` of a loopless multigraph, costs in `{0, …, W}`; parameter the number `m` of
edges; time `2^{O(m log log m/(log m)^{1/4})}` times `poly(m, W)`, deterministic, space
`poly(m, log W)`; via Zamir's reduction to `k`-Set Cover with `k = 3`, for each of his hash
functions, with weight `M + cost(e, c)` on the set of edge `e` and colour `c`, weight `M` on every
other set, `M = mW + 1`, so that a cover of least weight has least size; then `thm:setcover`, and
the least value over the hash functions. As everywhere in `tab:further`, the bounds hold up to a
factor polynomial in the size of the input (and, for time, in `W`).

## What is stated here

`ZamirRowSpaceLogW`: one single-tape Turing machine (`Cslib.Turing.SingleTapeTM`, the model of
`RingCSPSpecSpaceLogW.ThmSetCoverSpaceLogW`) that reads an instance `I : LECInst` written as a list of
numbers in binary (`encNats I.nats`) and writes `optWord o`, where `o` is the least cost of a
proper list edge colouring, or `none` if there is none (`IsOptMin`), within
`c ⌈2^{c₀ m log₂ log₂(m+4)/(log₂(m+4))^{1/4}}⌉ (m + W + |input| + 1)^e` steps and
`c (m + |input| + 1)^e` cells, for every well-formed instance.

An instance has a number `n` of vertices, the bound `W`, and a list of edges `(u, v, L)` with
`u ≠ v < n` and `L` a list of pairs `(colour, cost)`, costs `≤ W`; parallel edges are allowed. A
colouring `χ` picks for every edge `i` an entry `χ i` of its list; it is proper if any two
distinct edges that share an end have different colours.

## Deviations

1. The time is `c ⌈2^{c₀ r(m)}⌉ (m + W + |input| + 1)^e` with `r(m) = m log₂ log₂(m+4) /
   (log₂(m+4))^{1/4}` (the `+4` keeps the logarithms defined and positive for small `m`), and
   the space `c (m + |input| + 1)^e`: `poly(m, log W)` up to the input-size factor of the
   paper's convention (the costs are written in binary, so `|input| ≥ log₂ W` when some cost is
   `W`, and `|input|` is polynomial in `m`, `log W`, the total list length `Σ_e |L_e|` and the bit lengths
   of the colour names; the list length is not bounded in `m`, and the set cover instances of the
   proof have at least `Σ_e |L_e|` sets, so the input factor is needed). Small `m` (below a
   constant) is covered by the existential constants (`κ ≤ 1/3` of `thm:setcover` needs a
   universe of at least `2^81` elements; the proof pads the universe or uses brute force). `W` is part of the
   input (`nats`), as in `RingCSPSpecCont.SCInst`.
2. A list may repeat a colour (with different costs); a colouring picks an entry, so a repeated
   colour is a choice between its costs. An edge with an empty list has no colouring; `m = 0`
   has the empty colouring of cost `0`.
3. Colours are natural numbers of any size (written in binary); the hash functions of the proof
   act on vertex–colour pairs.
-/
module

public import RingCSP.SpecSpaceLogW

@[expose] public section

namespace RingCSPSpecZamir

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecSpace2

/-- A list edge colouring instance: `n` vertices, the cost bound `W`, and the edges
`(u, v, L)` with `L` the list of the allowed pairs `(colour, cost)`. -/
structure LECInst where
  n : ℕ
  W : ℕ
  edges : List (ℕ × ℕ × List (ℕ × ℕ))

namespace LECInst

variable (I : LECInst)

/-- The number of edges. -/
def m : ℕ := I.edges.length

/-- Ends `< n`, no loops, costs `≤ W`. -/
def WellFormed : Prop :=
  ∀ e ∈ I.edges, e.1 < I.n ∧ e.2.1 < I.n ∧ e.1 ≠ e.2.1 ∧ ∀ p ∈ e.2.2, p.2 ≤ I.W

/-- Edge `i`. -/
def edge (i : ℕ) : ℕ × ℕ × List (ℕ × ℕ) := I.edges.getD i (0, 0, [])

/-- The entry `(colour, cost)` that `χ` picks for edge `i`. -/
def pick (χ : ℕ → ℕ) (i : ℕ) : ℕ × ℕ := (I.edge i).2.2.getD (χ i) (0, 0)

/-- Edges `i` and `j` share an end. -/
def Incident (i j : ℕ) : Prop :=
  (I.edge i).1 = (I.edge j).1 ∨ (I.edge i).1 = (I.edge j).2.1 ∨
    (I.edge i).2.1 = (I.edge j).1 ∨ (I.edge i).2.1 = (I.edge j).2.1

/-- `χ` is a proper list edge colouring: an entry of the list of every edge, and distinct
colours on any two distinct edges that share an end. -/
def IsProper (χ : ℕ → ℕ) : Prop :=
  (∀ i < I.m, χ i < (I.edge i).2.2.length) ∧
    ∀ i < I.m, ∀ j < I.m, i ≠ j → I.Incident i j → (I.pick χ i).1 ≠ (I.pick χ j).1

/-- The total cost `Σ_e cost(e, χ e)`. -/
def cost (χ : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range I.m, (I.pick χ i).2

/-- The description as a list of numbers: `[n, W, m]`, then for every edge `u, v, |L|` and the
pairs of `L`. -/
def nats : List ℕ :=
  [I.n, I.W, I.edges.length] ++
    (I.edges.map fun e => [e.1, e.2.1, e.2.2.length] ++ e.2.2.flatMap fun p => [p.1, p.2]).flatten

end LECInst

/-- The exponent `m log₂ log₂(m+4) / (log₂(m+4))^{1/4}`. -/
noncomputable def zRate (m : ℕ) : ℝ :=
  m * Real.logb 2 (Real.logb 2 ((m : ℝ) + 4)) / (Real.logb 2 ((m : ℝ) + 4)) ^ (1 / 4 : ℝ)

/-- The time bound `c ⌈2^{c₀ r(m)}⌉ (m + W + |input| + 1)^e`. -/
noncomputable def zBound (c₀ : ℝ) (c e : ℕ) (I : LECInst) : ℕ :=
  c * ⌈(2 : ℝ) ^ (c₀ * zRate I.m)⌉₊ * (I.m + I.W + (encNats I.nats).length + 1) ^ e

/-- The last row of `tab:further`, with time and space: one machine computes the least total
cost of a proper list edge colouring (or reports that there is none). -/
def ZamirRowSpaceLogW : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : LECInst, I.WellFormed →
        ∃ o : Option ℕ, IsOptMin o I.IsProper I.cost ∧
          OutputsWithinTimeSpace M ((encNats I.nats).map enc) ((optWord o).map enc)
            (zBound c₀ c e I) (c * (I.m + (encNats I.nats).length + 1) ^ e)

end RingCSPSpecZamir
