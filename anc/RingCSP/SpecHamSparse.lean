/-
Ring CSP paper, Lean specification: the deterministic sparsification for Hamiltonian cycles of
Ajaykrishnan, Lokshtanov, Saurabh and Xue (arXiv:2612.06420, https://arxiv.org/abs/2612.06420,
"ALSX" below), which the revised paper uses in place of `lem:cycle-containers` (statements only, no
proofs).

## The statement of ALSX

Let `G` be a digraph on `n ≥ 2` vertices in which every arc has an integer cost given in binary,
let `ℓ` be the length of this input, let `1 ≤ r ≤ n` be an integer and let `d = 36 ⌈n/r⌉²`. There
is a deterministic algorithm that uses `n^{O(r)} ℓ^{O(1)}` time and polynomial space and outputs a
list of at most `n^{O(r)}` spanning subgraphs `H` of `G` such that

* every output graph `H` has maximum out-degree at most `d`, and
* if `G` has a Hamiltonian cycle, some output graph `H` contains a minimum-cost Hamiltonian cycle
  of `G`.

ALSX count the working space only, not the output ("our algorithms output their lists one element
at a time").

## Model

As `RingCSPSpecCont`/`RingCSPSpecSpace2`: a Cslib single-tape Turing machine, every step counts, one machine
fixed before the instance, inputs and outputs are binary words written through an injective
`enc : Bool → Γ`, and `OutputsWithinTimeSpace` bounds time and space (every tape cell, input and
output included) of ONE run.

The list is given by RANDOM ACCESS: on input `(r, i, G)` the machine outputs the `i`-th entry of
the list, which is either nothing (`none`, written as `[false]`) or a spanning subgraph, written as
`true` followed by a mask with one bit per arc of `G` (in input order; bit `1` keeps the arc). The
list is the sequence of entries for `i < (n²)^r`, with the `none` entries skipped; so it has at
most `(n²)^r = n^{2r}` graphs (ALSX: at most `n^{2r}`). Running the machine for `i = 0, 1, …` lists
the graphs one at a time in space `c (n + ℓ + 1)^e` (the index `i` has `O(r log n)` bits), which is
the paper's "polynomial space, output not counted"; the total time is `n^{2r}` times the time per
entry, again `n^{O(r)} ℓ^{O(1)}`.

## Instances

`ZDigraph`: vertices `0, …, n − 1`, arcs `(u, v, c)` with `u ≠ v`, `u, v < n`, integer cost
`c : ℤ`, at most one arc for each ordered pair (`WellFormed`). A cost is written as the natural
number `zcode c = 2|c|` for `c ≥ 0` and `2|c| − 1` for `c < 0` (a bijection `ℤ → ℕ`). Input:
`encNats (r :: i :: [n, |E|] ++ u₁ :: v₁ :: zcode c₁ :: …)`. A Hamiltonian cycle is a successor
function `s : Fin n → Fin n` with an arc `(v, s v)` for every `v` and one orbit, as in
`RingCSPSpecCont`; its cost is `Σ_v cost(v, s v)`.

## Deviations from ALSX

1. Output by random access (see Model). This is at least as strong as a list written one graph at
   a time: the time and space bounds hold for every single entry.
2. `n^{O(r)} ℓ^{O(1)}` becomes `c (n + 1)^{c r} (n + ℓ + 1)^e` and "polynomial space" becomes
   `c (n + ℓ + 1)^e`, with absolute constants `c, e` shared by time and space; `ℓ` is the length
   of the whole input word (including `r` and `i`). `n` is added to `ℓ` because `n` is written in
   binary and may exceed `ℓ` when vertices have no arcs (whether ALSX's input format makes
   `n ≤ ℓ` was not checked; the added `n` makes the bound hold either way).
3. Digraphs are simple (no loops, no parallel arcs), so a Hamiltonian cycle is the same as its
   successor function.
4. The number of graphs is bounded by `n^{2r}` through the index range, so the bound "`n^{O(r)}`
   graphs" is stated with the explicit exponent `2r` that ALSX prove.
5. The degree bound `d = 36 ⌈n/r⌉²` is ALSX's exactly (`alsxD`, with `⌈n/r⌉ = (n + r − 1)/r`,
   meaningful for `r ≥ 1`).
6. Harmless details: the list may repeat graphs (and has `none` entries); the vertex order used by
   the proof is the numeric one; `ℓ` includes the `O(r log n)` bits of `i`. Padding the bounds with
   `n` costs nothing where it matters: a Hamiltonian cycle has `n` arcs, so `n ≤ ℓ` whenever `G`
   has one, and otherwise all entries may be `none`. The exponent `2r` of the list size is the
   bound in the last paragraph of ALSX's proof (fewer than `n²` arcs, so at most `n^{2r}` sets of
   fewer than `r` arcs). An entry is a mask of `G`'s arcs, not a graph word: a consumer
   (`thm:tsp`) rebuilds `H` from `G` and the mask.
-/
module

public import RingCSP.SpecSpace2

@[expose] public section

namespace RingCSPSpecHamSparse

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecSpace2

/-- A digraph on the vertices `0, …, n − 1` with integer arc costs. -/
structure ZDigraph where
  n : ℕ
  arcs : List (ℕ × ℕ × ℤ)

/-- The code of an integer as a natural number: `2|c|` for `c ≥ 0`, `2|c| − 1` for `c < 0`. -/
def zcode (c : ℤ) : ℕ := if 0 ≤ c then 2 * c.natAbs else 2 * c.natAbs - 1

namespace ZDigraph

variable (G : ZDigraph)

/-- No loops, ends `< n`, at most one arc for each ordered pair. -/
def WellFormed : Prop :=
  (∀ a ∈ G.arcs, a.1 < G.n ∧ a.2.1 < G.n ∧ a.1 ≠ a.2.1) ∧
    (G.arcs.map fun a => (a.1, a.2.1)).Nodup

/-- There is an arc from `u` to `v`. -/
def IsArc (u v : ℕ) : Prop := ∃ c, (u, v, c) ∈ G.arcs

/-- The cost of the arc from `u` to `v` (0 if there is none). -/
def arcCost (u v : ℕ) : ℤ :=
  ((G.arcs.find? fun a => a.1 = u ∧ a.2.1 = v).map fun a => a.2.2).getD 0

/-- A Hamiltonian cycle as a successor function: arcs `(v, s v)` and a single orbit. -/
def IsHam (s : Fin G.n → Fin G.n) : Prop :=
  (∀ v : Fin G.n, G.IsArc (v : ℕ) (s v : ℕ)) ∧ ∀ v w : Fin G.n, ∃ j : ℕ, s^[j] v = w

/-- The cost of a Hamiltonian cycle. -/
def hamCost (s : Fin G.n → Fin G.n) : ℤ := ∑ v : Fin G.n, G.arcCost (v : ℕ) (s v : ℕ)

/-- The spanning subgraph that keeps the arcs whose mask bit is `true` (arcs beyond the end of
the mask are dropped). -/
def sub (mask : List Bool) : ZDigraph :=
  ⟨G.n, ((G.arcs.zip mask).filter fun p => p.2).map Prod.fst⟩

/-- The out-degree of `v`. -/
def outDeg (v : ℕ) : ℕ := (G.arcs.filter fun a => a.1 = v).length

/-- `H` contains a minimum-cost Hamiltonian cycle of `G` (`H` has the same vertex set). -/
def ContainsMinHam (H : ZDigraph) : Prop :=
  ∃ s : Fin G.n → Fin G.n, G.IsHam s ∧ (∀ s', G.IsHam s' → G.hamCost s ≤ G.hamCost s') ∧
    ∀ v : Fin G.n, H.IsArc (v : ℕ) (s v : ℕ)

/-- The description of the graph as a list of numbers. -/
def nats : List ℕ :=
  [G.n, G.arcs.length] ++ (G.arcs.map fun a => [a.1, a.2.1, zcode a.2.2]).flatten

end ZDigraph

/-- ALSX's degree bound `d = 36 ⌈n/r⌉²`. -/
def alsxD (n r : ℕ) : ℕ := 36 * ((n + r - 1) / r) ^ 2

/-- The list entry as a word: `[false]` for nothing, `true :: mask` for a subgraph. -/
def entryWord : Option (List Bool) → List Bool
  | none => [false]
  | some mask => true :: mask

/-- The input word for parameter `r`, index `i` and graph `G`. -/
def alsxInput (G : ZDigraph) (r i : ℕ) : List Bool := encNats (r :: i :: G.nats)

/-- The time bound `c (n + 1)^{c r} (n + ℓ + 1)^e`. -/
def alsxTime (c e n r len : ℕ) : ℕ := c * (n + 1) ^ (c * r) * (n + len + 1) ^ e

/-- The space bound `c (n + ℓ + 1)^e`. -/
def alsxSpace (c e n len : ℕ) : ℕ := c * (n + len + 1) ^ e

/-- **The sparsification of ALSX** (arXiv:2612.06420), with random access to the list
(deviation 1): one machine `M` and constants `c, e`; for every well-formed `G` with `n ≥ 2` and
every `1 ≤ r ≤ n` there are entries `out i` (`i < n^{2r}`) such that

* on input `(r, i, G)`, `M` outputs the entry `out i` within time `c (n+1)^{cr} (n+ℓ+1)^e` and
  space `c (n+ℓ+1)^e`;
* every subgraph entry is a mask of the arcs of `G` whose subgraph has out-degree at most
  `36 ⌈n/r⌉²` at every vertex;
* if `G` has a Hamiltonian cycle, some entry is a subgraph that contains a minimum-cost
  Hamiltonian cycle of `G`. -/
def AlsxSparsify : Prop :=
  ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
    (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
    Function.Injective enc ∧
    ∀ G : ZDigraph, G.WellFormed → 2 ≤ G.n → ∀ r : ℕ, 1 ≤ r → r ≤ G.n →
      ∃ out : ℕ → Option (List Bool),
        (∀ i, i < (G.n * G.n) ^ r →
          OutputsWithinTimeSpace M ((alsxInput G r i).map enc) ((entryWord (out i)).map enc)
            (alsxTime c e G.n r (alsxInput G r i).length)
            (alsxSpace c e G.n (alsxInput G r i).length)) ∧
        (∀ i mask, i < (G.n * G.n) ^ r → out i = some mask →
          mask.length = G.arcs.length ∧ ∀ v, (G.sub mask).outDeg v ≤ alsxD G.n r) ∧
        ((∃ s, G.IsHam s) →
          ∃ i, i < (G.n * G.n) ^ r ∧ ∃ mask, out i = some mask ∧ G.ContainsMinHam (G.sub mask))

end RingCSPSpecHamSparse
