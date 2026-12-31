/-
Ring CSP paper, Lean specification: the results built on the container sparsification of Koana,
Kumabe and Nederlof (arXiv:2612.05927, "KKN" below) and on the packing sparsification of Kundu,
Panolan, Saurabh and Zehavi (arXiv:2612.10660, "KPSZ"), on single-tape Turing machines (statements
only, no proofs).

## Model

As `cor:boolean` (`RingCSPSpecGroup3.lean`), `cor:value` (`RingCSPSpecValue.lean`) and `cor:chromatic`
(`RingCSPSpecChrom.lean`): a Cslib single-tape Turing machine, every step counts, one machine fixed
before the instance (for `thm:packing`: one machine for each `d`, as the paper's `O_d`). Inputs and
outputs are binary words written in the tape alphabet `Γ` through an injective `enc : Bool → Γ`.
For `thm:packing` the two parts `ThmPackingPack` and `ThmPackingCover` are separate statements:
each chooses, for every `d`, its own machine and its own constants.

Only the TIME PARTS of `thm:setcover`, `thm:tsp` and `thm:subset-cycles` are stated: the paper also
claims polynomial space for them (deviation 1).

Why not an operations model. The four statements are about combinatorial algorithms whose answer
(a least weight, a count) is a function of Boolean data (a set system, a digraph, integer weights).
In a straight-line-program model with free bookkeeping (Part A, `RingCSPSpecWRate.lean`) the whole
answer could be computed by the free bookkeeping, and the container sparsification, the
membership oracles and the encodings into Ring CSPs are all bookkeeping; such a statement would be
empty. An Algolean query program with charged queries has the same hole (its continuations are
free Lean functions; see the header of `RingCSPSpecProg.lean`). The cheapest faithful model is the
step-machine model of the port (`Groundwork.Stepped` with `IsPolyT`: every step is a
polynomial-time function, steps are counted, states have a size), whose runs become single-tape
machine runs with a polynomial overhead by `RingCSP.Group3.stepped_singleTape` (already proved). As all
four bounds carry a polynomial factor (`poly(n, m, W)`, `|I|^{O_d(1)} poly(W)`), stating them for
the single-tape machine costs nothing beyond that bridge, so they are stated for single-tape
machines (house style).

## Instances, encodings, outputs

Numbers are written with `encNats` (a number is `true, b` per bit, then `false`). Every instance
carries its weight bound `W` (the paper's "weights in `{0, …, W}`"), and `WellFormed` requires all
weights to be `≤ W` (and, for set systems with a universe, all elements to be `< n`); the time bound is polynomial in the input length and in `W` (`W` in binary in
the input, so `poly(W)` is a genuine pseudo-polynomial factor, as in the paper).

* `k`-Set Cover (`SCInst`): universe `{0, …, n − 1}`, sets `F_0, …, F_{m−1}` (lists of elements
  `< n`; repetitions allowed, the set is the `toFinset`), weights `wt_i ≤ W`. Input
  `encNats ([n, W, m] ++ (|F_0| :: F_0) ++ … ++ [wt_0, …, wt_{m−1}])`. A cover is a set
  `S ⊆ {0, …, m−1}` of indices with `⋃_{i ∈ S} F_i = {0, …, n−1}`. Output: `optWord o`, with
  `o = some w` for the least weight `w` of a cover and `o = none` if there is no cover
  (`optWord none = []`, `optWord (some w) = true :: Nat.bits w`).
* Weighted packing (`PackInst`): `k`, `W`, sets `A_0, …, A_{m−1}` (lists of naturals), weights.
  A packing is a set of indices of pairwise disjoint sets, at most `k` of them. Output:
  `natWord` of the largest weight of a packing (the empty packing has weight 0).
* Max `k`-Coverage (`CovInst`): `k`, `W`, element weights `u_0, …, u_{n−1}` (the elements are
  `0, …, n − 1`; every element carries a weight, also the elements that lie in no set), sets of
  elements `< n`. Output: `natWord` of the largest weight
  `Σ_{v ∈ ⋃_{i ∈ S} A_i} u_v` over index sets `S` with `|S| ≤ k`.
* Digraphs (`Digraph`): vertices `0, …, n − 1`, `W`, arcs `(u, v, w)` with `u ≠ v`, `u, v < n`,
  `w ≤ W`, at most one arc for each ordered pair (`WellFormed`). Input
  `encNats ([n, W, |E|] ++ u₁ :: v₁ :: w₁ :: …)`. A Hamiltonian cycle is a successor function
  `s : Fin n → Fin n` with an arc `(v, s v)` for every `v` and one orbit (`∀ v w, ∃ j, s^[j] v = w`);
  as arcs are determined by their ends, these are exactly the Hamiltonian cycles as arc sets, each
  counted once. Its weight is `Σ_v wt(v, s v)`.
* Cycles through a subset (`VDigraph`): a digraph, vertex weights `vw_0, …, vw_{n−1} ≤ W`, and an
  optional depot (`dep = 0`: none, `dep = r + 1`: the depot `r`). A cycle is a list of at least
  two distinct vertices with an arc from each to the next and from the last to the first; with a
  depot, only cycles through it count. Input `encNats (I.nats)`; for Orienteering the budget `b`
  is written first: `encNats (b :: I.nats)`.

## Time bounds

* `thm:setcover`: `c · ⌈2^{c₀ κ log₂(1/κ) n}⌉ · (n + W + |input| + 1)^e`, `κ = k/√log₂ n`, for all
  `n ≥ 2`, `k ≥ 1` with `κ ≤ 1/3` and all sets of size `≤ k`. `c₀, c, e` absolute.
* `thm:packing`: `c · ⌈2^{c₀ k r₂^{1−1/d}/r₁^{1/(2d)}}⌉ · (|input| + W + 1)^e`, `r₁ = log₂(k + 2)`,
  `r₂ = log₂ log₂(k + 4)`; for every `d ≥ 2` constants `c₀, c, e` and a machine, chosen separately
  for packing (`ThmPackingPack`) and for coverage (`ThmPackingCover`), for all instances with sets
  of size `≤ d`.
* `thm:tsp`, `thm:subset-cycles`: `c · ⌈2^{c₀ τ(n)}⌉ · (n + |input| + W + 1)^e` with
  `τ(n) = n (log₂ log₂(n + 4))² / √log₂(n + 4)`; constants absolute; for the counting part of
  `thm:tsp`, for every `a` (the constant of "`O(n log² n)` arcs": `|E| ≤ a n log₂²(n + 4)`)
  constants depending on `a`.

## Deviations from the paper

1. Space is not stated in this file; the space bounds are stated in the files `RingCSPSpecSpace*.lean`.
2. "`poly(n, m, W)`", "`|I|^{O_d(1)} poly(W)`" and "`poly(W)`" become `(size + W + 1)^e` with the
   input length as size (plus `n`, which is written in binary and may exceed the input length when
   elements or vertices occur nowhere). For `thm:tsp`/`thm:subset-cycles` the paper's bound has no
   input-length factor; the input has `≤ n² (log₂ n + log₂ W + O(1))` bits, so the two forms are
   equivalent up to the constants.
3. Logarithms are binary (`Real.logb 2`); `log log n/√log n` is written with `n + 4` in place of
   `n` (positive for all `n`, asymptotically equal), as in `RingCSPSpecChrom.lean` and
   `RingCSPSpecWRate.lean`. For `thm:packing` the paper's `r₁, r₂` are used literally.
4. Constants: the paper's `O(·)` in the exponent becomes `c₀`, absolute for `thm:setcover`,
   `thm:tsp`, `thm:subset-cycles`, and depending on `d` for `thm:packing` (`O_d`); for the counting
   part of `thm:tsp` (`ThmTspCount`) the constants AND the machine may depend on the arc-density
   constant `a` (the statement is `∀ a, ∃ M`).
5. Concrete instances: sets and arcs are lists; repeated sets are allowed (as indices); empty
   sets are allowed. They are never needed in a cover. Packings are sets of INDICES, and empty
   sets are disjoint from everything (also from each other), so several empty sets can be packed
   together and their weights add (up to `k` indices in all); likewise a coverage solution may
   use empty sets. This is a reading of the paper's statement for set systems with empty or
   repeated members, and the theorem remains true for it (empty sets are just sets of size
   `0 ≤ d`). Digraphs are
   simple (no loops, no parallel arcs), so a Hamiltonian cycle is the same as its successor
   function; `n ≥ 2` is required in `thm:tsp`. The paper's undirected remark ("replace every
   edge by its two orientations") is not stated separately.
6. Outputs: a least weight with "`∞` if there is none" is an `Option ℕ` (`optWord`); "the number
   of Hamiltonian cycles of each weight" is the list of the counts for the weights
   `0, 1, …, n W` (every Hamiltonian cycle has weight `≤ n W`), written with `encNats`.
7. `thm:subset-cycles`: the three problems with and without a depot are stated as one input with
   an optional depot. Longest Cycle uses the same instance (it carries arc and vertex weights and
   ignores them). Longest Cycle and Prize-Collecting TSP return `none` when there is no cycle
   (through the depot, if there is one); Orienteering returns `none` if no cycle (through the
   depot) has weight `≤ b`.
8. `thm:packing`: `k` is part of the input; packings and coverings are of at most `k` sets (as in
   the paper). The machine is fixed for each `d` (separately for `ThmPackingPack` and
   `ThmPackingCover`); `d` is not part of the input.
9. Harmless strengthenings: `thm:tsp` is stated for all `W ≥ 0` (the case `W = 0` included), and
   `thm:packing` for all `k ≥ 0` (for `k = 0` the answer is 0).
-/
module

public import RingCSP.SpecUniform

@[expose] public section

namespace RingCSPSpecCont

open RingCSPSpec RingCSPSpecUniform

/-! ## Outputs and optima -/

/-- An optional number: `[]` for `none`, `true` followed by the binary digits for `some w`. -/
def optWord : Option ℕ → List Bool
  | none => []
  | some w => true :: natWord w

/-- `o` is the least value of `f` on the `x` with `P x`, or `none` if there is none. -/
def IsOptMin {α : Type} (o : Option ℕ) (P : α → Prop) (f : α → ℕ) : Prop :=
  (o = none ↔ ∀ x, ¬ P x) ∧
    ∀ w, o = some w → (∃ x, P x ∧ f x = w) ∧ ∀ x, P x → w ≤ f x

/-- `o` is the largest value of `f` on the `x` with `P x`, or `none` if there is none. -/
def IsOptMax {α : Type} (o : Option ℕ) (P : α → Prop) (f : α → ℕ) : Prop :=
  (o = none ↔ ∀ x, ¬ P x) ∧
    ∀ w, o = some w → (∃ x, P x ∧ f x = w) ∧ ∀ x, P x → f x ≤ w

/-- `w` is the largest value of `f` on the `x` with `P x` (which exist). -/
def IsMax {α : Type} (w : ℕ) (P : α → Prop) (f : α → ℕ) : Prop :=
  (∃ x, P x ∧ f x = w) ∧ ∀ x, P x → f x ≤ w

/-! ## `thm:setcover`: weighted `k`-Set Cover -/

/-- A weighted set cover instance on the universe `{0, …, n − 1}`. -/
structure SCInst where
  n : ℕ
  W : ℕ
  sets : List (List ℕ)
  wt : List ℕ

namespace SCInst

variable (I : SCInst)

/-- The number of sets. -/
def m : ℕ := I.sets.length

/-- One weight per set, all `≤ W`; elements `< n`. -/
def WellFormed : Prop :=
  I.wt.length = I.sets.length ∧ (∀ F ∈ I.sets, ∀ u ∈ F, u < I.n) ∧ ∀ w ∈ I.wt, w ≤ I.W

/-- The set with index `i`. -/
def setOf (i : ℕ) : Finset ℕ := (I.sets.getD i []).toFinset

/-- The weight of the set with index `i`. -/
def wtOf (i : ℕ) : ℕ := I.wt.getD i 0

/-- A cover: a set of indices whose sets have union `{0, …, n − 1}`. -/
def IsCover (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, i < I.m) ∧ S.biUnion I.setOf = Finset.range I.n

/-- The weight of a set of indices. -/
def weight (S : Finset ℕ) : ℕ := ∑ i ∈ S, I.wtOf i

/-- The description as a list of numbers. -/
def nats : List ℕ :=
  [I.n, I.W, I.sets.length] ++ (I.sets.map fun F => F.length :: F).flatten ++ I.wt

end SCInst

/-- The rate `κ log₂(1/κ) n` with `κ = k/√log₂ n`. -/
noncomputable def scRate (k n : ℕ) : ℝ :=
  let κ : ℝ := k / Real.sqrt (Real.logb 2 n)
  κ * Real.logb 2 (1 / κ) * n

/-- The time bound `c · ⌈2^{c₀ κ log₂(1/κ) n}⌉ · (n + W + |input| + 1)^e`. -/
noncomputable def scBound (c₀ : ℝ) (c e k : ℕ) (I : SCInst) : ℕ :=
  c * ⌈(2 : ℝ) ^ (c₀ * scRate k I.n)⌉₊ * (I.n + I.W + (encNats I.nats).length + 1) ^ e

/-- Paper `thm:setcover` (= `cor:setcover` of the paper), TIME PART only (the paper's
polynomial-space claim is not stated, see deviation 1): one machine computes the least weight of a
cover (or reports that there is none) within `c · ⌈2^{c₀ κ log₂(1/κ) n}⌉ · (n + W + |input| + 1)^e`
steps, for all `n ≥ 2`, `k ≥ 1` with `κ = k/√log₂ n ≤ 1/3` and all instances whose sets have at most
`k` elements. The machine does not receive `k` (it is not in the input); the weights `≤ W` and the
elements `< n` come from `WellFormed`. -/
def ThmSetCover : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ (I : SCInst) (k : ℕ), I.WellFormed → 2 ≤ I.n → 1 ≤ k →
        (k : ℝ) / Real.sqrt (Real.logb 2 I.n) ≤ 1 / 3 →
        (∀ i < I.m, (I.setOf i).card ≤ k) →
        ∃ o : Option ℕ, IsOptMin o I.IsCover I.weight ∧
          M.OutputsWithinTime ((encNats I.nats).map enc) ((optWord o).map enc)
            (scBound c₀ c e k I)

/-! ## `thm:packing`: weighted `d`-Set Packing and Max `k`-Coverage -/

/-- A weighted packing instance: at most `k` sets, sets `A_i`, weights `wt_i ≤ W`. -/
structure PackInst where
  k : ℕ
  W : ℕ
  sets : List (List ℕ)
  wt : List ℕ

namespace PackInst

variable (I : PackInst)

/-- The number of sets. -/
def m : ℕ := I.sets.length

/-- One weight per set, all `≤ W`. -/
def WellFormed : Prop := I.wt.length = I.sets.length ∧ ∀ w ∈ I.wt, w ≤ I.W

/-- The set with index `i`. -/
def setOf (i : ℕ) : Finset ℕ := (I.sets.getD i []).toFinset

/-- The weight of the set with index `i`. -/
def wtOf (i : ℕ) : ℕ := I.wt.getD i 0

/-- A packing: at most `k` indices of pairwise disjoint sets. -/
def IsPacking (P : Finset ℕ) : Prop :=
  (∀ i ∈ P, i < I.m) ∧ P.card ≤ I.k ∧ (P : Set ℕ).PairwiseDisjoint I.setOf

/-- The weight of a set of indices. -/
def weight (P : Finset ℕ) : ℕ := ∑ i ∈ P, I.wtOf i

/-- The description as a list of numbers. -/
def nats : List ℕ :=
  [I.k, I.W, I.sets.length] ++ (I.sets.map fun A => A.length :: A).flatten ++ I.wt

end PackInst

/-- A Max `k`-Coverage instance: elements `0, …, n − 1` with weights `u`, sets of elements. -/
structure CovInst where
  k : ℕ
  W : ℕ
  u : List ℕ
  sets : List (List ℕ)

namespace CovInst

variable (I : CovInst)

/-- The number of sets. -/
def m : ℕ := I.sets.length

/-- Elements are `< n = |u|`; element weights `≤ W`. -/
def WellFormed : Prop := (∀ A ∈ I.sets, ∀ v ∈ A, v < I.u.length) ∧ ∀ w ∈ I.u, w ≤ I.W

/-- The set with index `i`. -/
def setOf (i : ℕ) : Finset ℕ := (I.sets.getD i []).toFinset

/-- At most `k` indices of sets. -/
def Feasible (S : Finset ℕ) : Prop := (∀ i ∈ S, i < I.m) ∧ S.card ≤ I.k

/-- The weight of the union of the sets with indices in `S`. -/
def value (S : Finset ℕ) : ℕ := ∑ v ∈ S.biUnion I.setOf, I.u.getD v 0

/-- The description as a list of numbers. -/
def nats : List ℕ :=
  [I.k, I.W, I.u.length] ++ I.u ++ [I.sets.length] ++ (I.sets.map fun A => A.length :: A).flatten

end CovInst

/-- The rate `k r₂^{1−1/d}/r₁^{1/(2d)}`, `r₁ = log₂(k+2)`, `r₂ = log₂ log₂(k+4)`. -/
noncomputable def pkRate (d k : ℕ) : ℝ :=
  let r₁ : ℝ := Real.logb 2 (k + 2)
  let r₂ : ℝ := Real.logb 2 (Real.logb 2 (k + 4))
  k * r₂ ^ (1 - 1 / (d : ℝ)) / r₁ ^ (1 / (2 * (d : ℝ)))

/-- The time bound `c · ⌈2^{c₀ · pkRate d k}⌉ · (|input| + W + 1)^e`. -/
noncomputable def pkBound (c₀ : ℝ) (d c e k W len : ℕ) : ℕ :=
  c * ⌈(2 : ℝ) ^ (c₀ * pkRate d k)⌉₊ * (len + W + 1) ^ e

/-- Paper `thm:packing`, packing part: for every `d ≥ 2`, a machine (with constants, both chosen
for this `d`) computes the largest weight of a packing of at most `k` sets, for all instances whose
sets have at most `d` elements; the weights `≤ W` come from `WellFormed`. Packings are index sets,
so several empty sets may be packed together (deviation 5). -/
def ThmPackingPack : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : PackInst, I.WellFormed → (∀ i < I.m, (I.setOf i).card ≤ d) →
        ∃ w : ℕ, IsMax w I.IsPacking I.weight ∧
          M.OutputsWithinTime ((encNats I.nats).map enc) ((natWord w).map enc)
            (pkBound c₀ d c e I.k I.W (encNats I.nats).length)

/-- Paper `thm:packing`, coverage part: for every `d ≥ 2`, a machine (with constants, both chosen
for this `d`, independently of `ThmPackingPack`) computes the largest weight of the union of at most
`k` sets, for all instances whose sets have at most `d` elements. Every element `0, …, n − 1` has a
weight, also those in no set; the weights `≤ W` and the elements `< n` come from `WellFormed`. -/
def ThmPackingCover : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : CovInst, I.WellFormed → (∀ i < I.m, (I.setOf i).card ≤ d) →
        ∃ w : ℕ, IsMax w I.Feasible I.value ∧
          M.OutputsWithinTime ((encNats I.nats).map enc) ((natWord w).map enc)
            (pkBound c₀ d c e I.k I.W (encNats I.nats).length)

/-- Paper `thm:packing`: both parts. -/
def ThmPacking : Prop := ThmPackingPack ∧ ThmPackingCover

/-! ## `thm:tsp`: travelling salesperson -/

/-- A digraph on the vertices `0, …, n − 1` with arc weights `≤ W`: arcs `(u, v, weight)`. -/
structure Digraph where
  n : ℕ
  W : ℕ
  arcs : List (ℕ × ℕ × ℕ)

namespace Digraph

variable (G : Digraph)

/-- No loops, ends `< n`, weights `≤ W`, at most one arc for each ordered pair. -/
def WellFormed : Prop :=
  (∀ a ∈ G.arcs, a.1 < G.n ∧ a.2.1 < G.n ∧ a.1 ≠ a.2.1 ∧ a.2.2 ≤ G.W) ∧
    (G.arcs.map fun a => (a.1, a.2.1)).Nodup

/-- There is an arc from `u` to `v`. -/
def IsArc (u v : ℕ) : Prop := ∃ w, (u, v, w) ∈ G.arcs

/-- The weight of the arc from `u` to `v` (0 if there is none). -/
def arcWt (u v : ℕ) : ℕ := ((G.arcs.find? fun a => a.1 = u ∧ a.2.1 = v).map fun a => a.2.2).getD 0

/-- A Hamiltonian cycle as a successor function: arcs `(v, s v)` and a single orbit. -/
def IsHam (s : Fin G.n → Fin G.n) : Prop :=
  (∀ v : Fin G.n, G.IsArc (v : ℕ) (s v : ℕ)) ∧ ∀ v w : Fin G.n, ∃ j : ℕ, s^[j] v = w

/-- The weight of a Hamiltonian cycle. -/
def hamWt (s : Fin G.n → Fin G.n) : ℕ := ∑ v : Fin G.n, G.arcWt (v : ℕ) (s v : ℕ)

/-- The number of Hamiltonian cycles of weight `w`. -/
noncomputable def hamCount (w : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun s : Fin G.n → Fin G.n => G.IsHam s ∧ G.hamWt s = w).card

/-- The counts for the weights `0, …, n W`. -/
noncomputable def hamCounts : List ℕ := (List.range (G.n * G.W + 1)).map G.hamCount

/-- The description as a list of numbers. -/
def nats : List ℕ :=
  [G.n, G.W, G.arcs.length] ++ (G.arcs.map fun a => [a.1, a.2.1, a.2.2]).flatten

end Digraph

/-- The rate `n (log₂ log₂(n+4))² / √log₂(n+4)`. -/
noncomputable def tspRate (n : ℕ) : ℝ :=
  n * Real.logb 2 (Real.logb 2 (n + 4)) ^ 2 / Real.sqrt (Real.logb 2 (n + 4))

/-- The time bound `c · ⌈2^{c₀ · tspRate n}⌉ · (n + |input| + W + 1)^e`. -/
noncomputable def tspBound (c₀ : ℝ) (c e n W len : ℕ) : ℕ :=
  c * ⌈(2 : ℝ) ^ (c₀ * tspRate n)⌉₊ * (n + len + W + 1) ^ e

/-- Paper `thm:tsp`, first statement, TIME PART (deviation 1): one machine computes the least weight
of a Hamiltonian cycle (or reports that there is none) within
`c · ⌈2^{c₀ τ(n)}⌉ · (n + |input| + W + 1)^e` steps. All `W ≥ 0` are allowed (also `W = 0`); the
weights `≤ W` come from `WellFormed`. -/
def ThmTspMin : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
        ∃ o : Option ℕ, IsOptMin o G.IsHam G.hamWt ∧
          M.OutputsWithinTime ((encNats G.nats).map enc) ((optWord o).map enc)
            (tspBound c₀ c e G.n G.W (encNats G.nats).length)

/-- Paper `thm:tsp`, second statement, TIME PART (deviation 1): for every `a`, for digraphs with
`O(n log² n)` arcs (`|E| ≤ a n log₂²(n+4)`), a machine computes the number of Hamiltonian cycles of
each weight `0, …, n W` within the same bound; the machine and the constants depend on `a`. -/
def ThmTspCount : Prop :=
  ∀ a : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
        (G.arcs.length : ℝ) ≤ a * G.n * Real.logb 2 (G.n + 4) ^ 2 →
          M.OutputsWithinTime ((encNats G.nats).map enc) ((encNats G.hamCounts).map enc)
            (tspBound c₀ c e G.n G.W (encNats G.nats).length)

/-- Paper `thm:tsp`, time part: both statements. -/
def ThmTsp : Prop := ThmTspMin ∧ ThmTspCount

/-! ## `thm:subset-cycles`: Longest Cycle, Prize-Collecting TSP, Orienteering -/

/-- A digraph with vertex weights `vw` (one per vertex, `≤ W`) and an optional depot
(`dep = 0`: none; `dep = r + 1`: the depot `r < n`). -/
structure VDigraph where
  G : Digraph
  vw : List ℕ
  dep : ℕ

namespace VDigraph

variable (I : VDigraph)

/-- A well-formed digraph, `n` vertex weights `≤ W`, a depot `< n` if any. -/
def WellFormed : Prop :=
  I.G.WellFormed ∧ I.vw.length = I.G.n ∧ (∀ w ∈ I.vw, w ≤ I.G.W) ∧ I.dep ≤ I.G.n

/-- A cycle: at least two distinct vertices, an arc from each to the next and from the last to the
first, through the depot if there is one. -/
def IsCycle (c : List ℕ) : Prop :=
  2 ≤ c.length ∧ c.Nodup ∧ (∀ v ∈ c, v < I.G.n) ∧
    (∀ i < c.length, I.G.IsArc (c.getD i 0) (c.getD ((i + 1) % c.length) 0)) ∧
    (I.dep = 0 ∨ I.dep - 1 ∈ c)

/-- The arc weight `wt(H)` of a cycle. -/
def cycWt (c : List ℕ) : ℕ :=
  ((List.range c.length).map fun i => I.G.arcWt (c.getD i 0) (c.getD ((i + 1) % c.length) 0)).sum

/-- The prize `Σ_{v ∈ V(H)} wt(v)` of a cycle. -/
def prize (c : List ℕ) : ℕ := (c.map fun v => I.vw.getD v 0).sum

/-- The Prize-Collecting TSP cost `wt(H) + Σ_{v ∉ V(H)} wt(v)`. -/
def pcCost (c : List ℕ) : ℕ :=
  I.cycWt c + (((List.range I.G.n).filter fun v => decide (v ∉ c)).map fun v => I.vw.getD v 0).sum

/-- The description as a list of numbers. -/
def nats : List ℕ := I.G.nats ++ I.vw ++ [I.dep]

end VDigraph

/-- Paper `thm:subset-cycles`, Longest Cycle (with an optional depot), TIME PART (deviation 1). The
instance carries arc and vertex weights, which Longest Cycle ignores; the answer is `none` if there
is no cycle (through the depot, if any). -/
def ThmLongestCycle : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : VDigraph, I.WellFormed →
        ∃ o : Option ℕ, IsOptMax o I.IsCycle List.length ∧
          M.OutputsWithinTime ((encNats I.nats).map enc) ((optWord o).map enc)
            (tspBound c₀ c e I.G.n I.G.W (encNats I.nats).length)

/-- Paper `thm:subset-cycles`, Prize-Collecting TSP (with an optional depot), TIME PART
(deviation 1); the answer is `none` if there is no cycle (through the depot, if any). -/
def ThmPCTsp : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : VDigraph, I.WellFormed →
        ∃ o : Option ℕ, IsOptMin o I.IsCycle I.pcCost ∧
          M.OutputsWithinTime ((encNats I.nats).map enc) ((optWord o).map enc)
            (tspBound c₀ c e I.G.n I.G.W (encNats I.nats).length)

/-- Paper `thm:subset-cycles`, Orienteering with budget `b` (with an optional depot), TIME PART
(deviation 1); the answer is `none` if no cycle (through the depot, if any) has weight `≤ b`. -/
def ThmOrienteering : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ (b : ℕ) (I : VDigraph), I.WellFormed →
        ∃ o : Option ℕ, IsOptMax o (fun c => I.IsCycle c ∧ I.cycWt c ≤ b) I.prize ∧
          M.OutputsWithinTime ((encNats (b :: I.nats)).map enc) ((optWord o).map enc)
            (tspBound c₀ c e I.G.n I.G.W (encNats (b :: I.nats)).length)

/-- Paper `thm:subset-cycles`, time part: the three problems. -/
def ThmSubsetCycles : Prop := ThmLongestCycle ∧ ThmPCTsp ∧ ThmOrienteering

end RingCSPSpecCont
