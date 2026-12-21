/-
Ring CSP paper, Lean specification: the section `sec:sparsification` and the packing results of
`sec:weighted-problems` (statements only, no proofs).

## What the paper says

* `lem:partition`: for a query rule (a map from pairs `(S', H')` to "stop" or a pair `(Q, F)`,
  `Q ≠ ∅`, `F ⊆ ∂_Q H'`) whose runs stop, `𝓘(H)` is the disjoint union over the closed sets `S`
  of `{I ⊇ S : I ∈ 𝓘(H_S)}`, and every independent set lies in the family of its fingerprint.
* The paragraph before `prop:hypergraph-sparsify` reads the container lemma of Campos and Samotij
  ([Theorem A of arXiv:2408.06617](https://arxiv.org/abs/2408.06617), Combinatorica 46 (2026),
  DOI 10.1007/s00493-026-00214-1) as a query rule: for an `r`-uniform `H` (`r ≥ 2`) and a
  rational `p ∈ (0, 1/(8r²)]`, the run on EVERY set `X` (not only independent ones) has a
  fingerprint of at most `8r²p|V|` elements, at most `Σ_{j<r} C(|V|, j)` steps, and its final
  hypergraph is the singletons outside a set `C` plus edges of sizes `2..r` of `p`-weight `≤ p|C|`;
  the rule is computed in time `|V|^{O(r)}`.
* `prop:hypergraph-sparsify`: `γ = 4(64k²ε⁻¹log(4e/ε))^{k−1}`, `Δ = ⌈2kγ/ε⌉`; for a hypergraph
  on `N` elements with edges of size `≤ k`, at most `2^{ε(N+k)}` pairs `(S'_j, H'_j)`, `H'_j` on
  `V \ S'_j` with edges of size `≤ k`, at most `γ(N+k)` edges, degrees `≤ Δ`, partitioning
  `𝓘(H)` as `{S'_j ∪ I' : I' ∈ 𝓘(H'_j)}`; listed in time `2^{ε(N+k)} N^{O(k)}`.
* `lem:first-pieces`: for a 0/1 matrix over a field and a linear order on the rows, the number of
  distinct "first rows with a one" of the columns is at most the rank.
* `lem:heavy-containers` (a), (b), and `prop:containers` (the heavy-element container lemma, with
  the bound `|C_i ∩ T| ≤ d max_{S ∈ 𝒮_{≤ℓ}} |S ∩ T|`, fewer than `d^ℓ` containers, listing with
  `d^{2ℓ}|U|^{O(1)}` steps and an oracle for `𝒮_{≤ℓ}`, space `|U|^{O(1)}`).
* The universal hash list `𝓗_{n,N}` (paragraph before `lem:lopsided`), `lem:lopsided`,
  `lem:preferred-packing`, `prop:packing-sparsify`, and the space bound of `thm:packing`.
* Logarithms are binary (paper, line 171).

## What is stated here

Phase 1 (proved by the proof files, assembled in `RingCSP/Sparse/Final.lean`):

| Paper | Spec `Prop` | Model |
|---|---|---|
| `lem:partition` | `LemPartition` | finite types, `Finset` hypergraphs, runs by iteration |
| Theorem A of Campos and Samotij, in the paper's query-rule form | `ThmCamposSamotijA` | as above, `p : ℚ` |
| `prop:hypergraph-sparsify` (the list and its properties) | `PropHypergraphSparsify` | existence of the list |
| `lem:first-pieces` | `LemFirstPieces` | `Matrix` over a field |
| `lem:heavy-containers` | `LemHeavyContainers` | `Finset`s, real `d` |
| `prop:containers` (the containers and their bounds) | `PropContainers` | existence of the family |
| hash list `𝓗_{n,N}` | `HashUniversal` | explicit list |
| `lem:lopsided` (the list) | `LemLopsided` | existence of the list |

Phase 2 (stated below, section "Phase 2 targets"; NOT assembled,
single-tape machines with `OutputsWithinTimeSpace`, as `RingCSPSpecSpace2`):

| Paper | Spec `Prop` | Model |
|---|---|---|
| `lem:preferred-packing` | `LemPreferredPackingTM` | one machine, inputs `d, ρ, g`, instance |
| `prop:packing-sparsify` | `PropPackingSparsifyTM` | one machine, indexed access to the list |
| `thm:packing`, time and space | `ThmPackingSpace` (`ThmPackingPackSpace`, `ThmPackingCoverSpace`) | one machine per `d` |
| `thm:packing` (space version gives the time version) | `ImpliesPackingSpace` | `ThmPackingSpace → RingCSPSpecCont.ThmPacking` |

For phase 2d: the space bound `c (|input| + 1)^e` of `ThmPackingSpace`, independent of `W`, must
be confirmed against the log-`W` machinery of `RingCSP/SpaceLogW` (`RingCSPSpecSpaceLogW`) before
the units are written; if that engine only gives space polynomial in `|input|` with a different
dependence (or needs extra hypotheses on the bond-dimension-2 instances), `ThmPackingSpace`
must be weakened accordingly (a new version of this file). The running-time and space clauses of
`prop:hypergraph-sparsify`, `prop:containers` (oracle steps) and `lem:lopsided` (writing out) are
phase 2 as well and are not stated here (deviation 2).

## Deviations

1. Hypergraphs are `Finset (Finset V)` on a `Fintype V`; "a hypergraph on `V \ S'`" is a
   hypergraph on `V` whose edges are disjoint from `S'`; the family `{S' ∪ I' : I' ∈ 𝓘(H')}` is
   written `{I : S' ⊆ I ∧ I \ S' ∈ 𝓘(H')}`. "Disjoint union" over a list: an independent set lies
   in the family of exactly one index.
2. Phase 1 states the combinatorial content only: `PropHypergraphSparsify`, `PropContainers` and
   `LemLopsided` claim that the list (family) EXISTS, without the running time, the oracle step
   count or the space. The proofs construct the paper's lists explicitly (frozen definitions in
   `RingCSP/Sparse/Defs.lean`), so phase 2 adds the cost clauses to the same lists. These
   existence statements are not vacuous (the count bounds are not met by trivial lists); for
   `lem:preferred-packing` and `prop:packing-sparsify` the existence of the output is trivial,
   so they are stated only as machines (phase 2).
3. Query rules may depend on the whole pair `(S', H')`; runs are iterations of a step that is the
   identity once the rule stops, and "runs stop" is `StopsWithin R H T` for an explicit `T`
   (`lem:partition` takes any `T`; Campos–Samotij gives `T = Σ_{j<r} C(|V|, j)`, the degree rule
   `T = |V|`). Ties in the rules are broken by an arbitrary (classical) choice: the analysis uses
   only the minimality of `s` and the inclusion-maximality of `L` (Campos–Samotij, step (2c)).
4. `ThmCamposSamotijA` states the properties of the paper's reading of Theorem A (every `X`, the
   step bound, the form of the final hypergraph), not Theorem A as stated by Campos and Samotij
   (functions `g`, `f` on independent sets); the latter follows from it (not stated). The rule is
   existential; that it is computed in time `|V|^{O(r)}` is phase 2.
6. `lem:lopsided`: subsets of `[N] = {1, …, N}` as `Finset ℕ` inside `Icc 1 N`; the paper's list
   may repeat sets, the stated list is any list (its length is bounded).
7. `lem:first-pieces`: the first row of a column is `Finset.min` (in `WithTop P`) of the rows with
   entry `1`; columns without a one are left out, as in the paper.
8. Phase 2 statements: input sizes as in `RingCSPSpecCont`; the polynomial factor `|I|^{O(1)}` with
   `|I| ≥ n + m` becomes `(n + |input| + 1)^e` (`n` is written in binary); for `thm:packing` the
   space is `c (|input| + 1)^e`, independent of `W` (paper: `|I|^{O_d(1)}`, `W` binary in `I`).
   Indices are `0, …, m − 1` and `ω_i = 2^m wt_i + 2^{m−1−i}` (the paper's `2^{m−i}` for
   `i ∈ [m]`). `PropPackingSparsifyTM` gives indexed access to the list (the `i`-th set on input
   `i`) and bounds the length of the list. `1 ≤ d` and `1 ≤ ρ` are hypotheses, as in the paper
   (`lem:preferred-packing` and `prop:packing-sparsify` take integers `d, ρ ≥ 1`, and
   `prop:packing-sparsify` also `j ≥ 1`, which `2ρ ≤ j` implies in Lean).
11. Harmless strengthenings (each Lean statement implies the paper's): `ThmCamposSamotijA` adds
   `E ⊆ C` for the edges `E ∈ G` (the paper's `G` is a hypergraph on `C`, and CS's `G = H_J^{>1}`
   lies in `C` as `H_J` is an antichain); `LemHeavyContainers` (a) adds `(aY 𝒜 Y).Nonempty` to
   the conclusion (it follows: `S` has an `ℓ`-subset `A ⊇ Y` in `𝒜`); in `LemHeavyContainers` (b)
   and `PropContainers` `T` is any `Finset` (the paper: `T ⊆ U`; both sides only see `T ∩ U`);
   `d` is real in `PropContainers` (the paper: rational; real in `lem:heavy-containers`);
   `PropContainers` states `C ⊆ U` together with the bounds; `Hyp` allows the empty edge (inputs of `PropHypergraphSparsify` have nonempty
   edges, outputs too, deviation 10; `LemPartition` and `ThmCamposSamotijA` cover more inputs);
   `PropHypergraphSparsify` requires nonempty input edges (as the paper's hypergraphs);
   `LemPreferredPackingTM` accepts any list `g` (entries outside `[n]` are ignored, as `IsPackIn`
   only uses `g ∩ A_i`; the paper: `g ⊆ [n]`); `SPInst` allows duplicate sets (the paper's
   `A_1, …, A_m` is a list); `HashUniversal` does not state `P ≤ 2n` (Bertrand; used only inside
   the proofs, `HashLen_lt`).
12. Phase-2 encodings: inputs are `encNats` of lists of naturals (`RingCSPSpecCont`); `g` is
   length-prefixed (`g.length :: g`) and sets of `SPInst.nats` are length-prefixed; the time
   factor `n^{O(1 + log ρ)}` is `(n+2)^{c(1 + Nat.log 2 ρ)}` (base `n + 2 ≥ 2`, floor of `log₂`,
   which differs from `⌈log₂ ρ⌉` by at most `1`, absorbed in `c`); outputs are `optListWord`
   (`[]` for "none", else `true` followed by `encNats` of the list); the listed sets of
   `prop:packing-sparsify` are duplicate-free lists of indices (`Nodup`); `j ≥ 1` is implicit
   (`2ρ ≤ j`, `1 ≤ ρ`).
9. The constant `3` in place of `e` (`d_c = 4(3n/ℓ_c)²` in `prop:linkages`, used by
   `lem:cycle-containers`, and `𝖽 = 2^14 (48 j/ρ)^d = 2^14 (16·3·j/ρ)^d` in
   `prop:packing-sparsify`) does not appear in any Lean statement: `prop:packing-sparsify` is
   stated with `2^{c₀ d}`, and no spec file states `prop:linkages` or `lem:cycle-containers`
   (they are internal to `RingCSP/Cont/`, whose `hD n = 72 (⌊n/ℓ⌋+1)²` already rounds `e` up to `3`
   and uses `ℓ = ⌊n/⌊log₂(n+4)⌋²⌋ + 1` in place of `ℓ_c = ⌈n/log² n⌉`).
10. `prop:hypergraph-sparsify` outputs hypergraphs with nonempty edges (a hypergraph of the paper
   has nonempty edges by definition, so this is the paper's statement).
-/
module

public import RingCSP.SpecSpace2

@[expose] public section

namespace RingCSPSpecSparsify

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2

/-! ## Hypergraphs and query rules (`sec:query-contract`) -/

section QueryRules

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A hypergraph on `V`: a finite set of edges. -/
abbrev Hyp (V : Type) : Type := Finset (Finset V)

/-- `I` is independent in `H`: it contains no edge. -/
def IsIndep (H : Hyp V) (I : Finset V) : Prop := ∀ E ∈ H, ¬ E ⊆ I

/-- The link `∂_Q H = {E \ Q : Q ⊆ E ∈ H, E ≠ Q}`. -/
def link (Q : Finset V) (H : Hyp V) : Hyp V :=
  (H.filter fun E => Q ⊆ E ∧ E ≠ Q).image fun E => E \ Q

/-- `min H`: the edges that contain no other edge. -/
def minH (H : Hyp V) : Hyp V := H.filter fun E => ∀ E' ∈ H, E' ⊆ E → E' = E

/-- A query rule: `none` is "stop", `some (Q, F)` a query. -/
abbrev QueryRule (V : Type) : Type := Finset V → Hyp V → Option (Finset V × Hyp V)

/-- The queries of a rule are nonempty sets `Q` with `F ⊆ ∂_Q H'`. -/
def QueryRule.Valid (R : QueryRule V) : Prop :=
  ∀ S H Q F, R S H = some (Q, F) → Q.Nonempty ∧ F ⊆ link Q H

/-- One step of the run on `X` (the identity once the rule stops). -/
def runStep (R : QueryRule V) (X : Finset V) (st : Finset V × Hyp V) : Finset V × Hyp V :=
  match R st.1 st.2 with
  | none => st
  | some (Q, F) => if Q ⊆ X then (st.1 ∪ Q, minH (st.2 ∪ F)) else (st.1, minH (st.2 ∪ {Q}))

/-- The state `(S_t, H_t)` after `t` steps of the run of `R` on `H` and `X`. -/
def runN (R : QueryRule V) (H : Hyp V) (X : Finset V) (t : ℕ) : Finset V × Hyp V :=
  (runStep R X)^[t] (∅, H)

/-- Every run on `H` has stopped after `T` steps. -/
def StopsWithin (R : QueryRule V) (H : Hyp V) (T : ℕ) : Prop :=
  ∀ X, R (runN R H X T).1 (runN R H X T).2 = none

/-- The `p`-weight `Σ_{E ∈ G} p^{|E|}`. -/
def pw (p : ℚ) (G : Hyp V) : ℚ := ∑ E ∈ G, p ^ E.card

end QueryRules

/-- **`lem:partition`.** For a valid rule whose runs on `H` stop within `T` steps (fingerprint
`(runN R H X T).1`, final hypergraph `(runN R H X T).2`; `S` is closed if its fingerprint is
`S`): every independent set lies in the family of some closed set, the families of two closed
sets that share a member are equal, and every independent set lies in the family of its own
fingerprint, which is closed. -/
def LemPartition : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (R : QueryRule V) (H : Hyp V) (T : ℕ),
    R.Valid → StopsWithin R H T →
    (∀ I : Finset V, IsIndep H I ↔
      ∃ S, (runN R H S T).1 = S ∧ S ⊆ I ∧ IsIndep (runN R H S T).2 I) ∧
    (∀ I S S' : Finset V,
      (runN R H S T).1 = S → S ⊆ I → IsIndep (runN R H S T).2 I →
      (runN R H S' T).1 = S' → S' ⊆ I → IsIndep (runN R H S' T).2 I → S = S') ∧
    (∀ I : Finset V, IsIndep H I →
      (runN R H (runN R H I T).1 T).1 = (runN R H I T).1 ∧ (runN R H I T).1 ⊆ I ∧
        IsIndep (runN R H (runN R H I T).1 T).2 I)

/-- **Theorem A of Campos and Samotij** (arXiv:2408.06617), in the form read in the paper before
`prop:hypergraph-sparsify`: for `r ≥ 2`, an `r`-uniform `H` and `0 < p ≤ 1/(8r²)` there is a valid
rule whose runs on `H` stop within `T = Σ_{j<r} C(|V|, j)` steps, such that for EVERY `X` the
fingerprint has at most `8r²p|V|` elements and the final hypergraph consists of the singletons
outside a set `C` and edges `G` of sizes `2, …, r` inside `C` with `w_p(G) ≤ p|C|`. -/
def ThmCamposSamotijA : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (H : Hyp V) (p : ℚ),
    2 ≤ r → (∀ E ∈ H, E.card = r) → 0 < p → p ≤ 1 / (8 * r ^ 2) →
    ∃ R : QueryRule V, R.Valid ∧
      StopsWithin R H (∑ j ∈ range r, (Fintype.card V).choose j) ∧
      ∀ X : Finset V,
        ((runN R H X (∑ j ∈ range r, (Fintype.card V).choose j)).1.card : ℚ) ≤
            8 * r ^ 2 * p * Fintype.card V ∧
        ∃ (C : Finset V) (G : Hyp V),
          (runN R H X (∑ j ∈ range r, (Fintype.card V).choose j)).2 =
              ((univ \ C).image fun v => ({v} : Finset V)) ∪ G ∧
          (∀ E ∈ G, 2 ≤ E.card ∧ E.card ≤ r ∧ E ⊆ C) ∧ pw p G ≤ p * C.card

/-! ## `prop:hypergraph-sparsify` -/

/-- `γ = 4 (64 k² ε⁻¹ log₂(4e/ε))^{k−1}`. -/
noncomputable def hsGamma (k : ℕ) (ε : ℝ) : ℝ :=
  4 * (64 * (k : ℝ) ^ 2 / ε * Real.logb 2 (4 * Real.exp 1 / ε)) ^ (k - 1)

/-- `Δ = ⌈2kγ/ε⌉`. -/
noncomputable def hsDelta (k : ℕ) (ε : ℝ) : ℕ := ⌈2 * (k : ℝ) * hsGamma k ε / ε⌉₊

/-- The degree of `v` in `G`: the number of edges that contain `v`. -/
def deg {V : Type} [DecidableEq V] (G : Hyp V) (v : V) : ℕ := (G.filter fun E => v ∈ E).card

/-- **`prop:hypergraph-sparsify`** (the list; its running time is phase 2): for `k ≥ 2`,
`ε ∈ (0, 1]` and a hypergraph with nonempty edges of size `≤ k` on `N` elements, a list of at most
`2^{ε(N+k)}` pairs `(S', H')`, `H'` with nonempty edges of size `≤ k` disjoint from `S'`, at most
`γ(N+k)` edges and all degrees `≤ Δ`, whose families `{I : S' ⊆ I, I \ S' ∈ 𝓘(H')}` partition
`𝓘(H)`. -/
def PropHypergraphSparsify : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (ε : ℝ), 2 ≤ k → 0 < ε → ε ≤ 1 →
    ∀ H : Hyp V, (∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) →
    ∃ L : List (Finset V × Hyp V),
      (L.length : ℝ) ≤ (2 : ℝ) ^ (ε * (Fintype.card V + k)) ∧
      (∀ x ∈ L, (∀ E ∈ x.2, E.Nonempty ∧ E.card ≤ k ∧ Disjoint E x.1) ∧
        (x.2.card : ℝ) ≤ hsGamma k ε * (Fintype.card V + k) ∧
        ∀ v, deg x.2 v ≤ hsDelta k ε) ∧
      (∀ I : Finset V, IsIndep H I ↔ ∃ x ∈ L, x.1 ⊆ I ∧ IsIndep x.2 (I \ x.1)) ∧
      (∀ (I : Finset V) (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        L[i].1 ⊆ I → IsIndep L[i].2 (I \ L[i].1) →
        L[j].1 ⊆ I → IsIndep L[j].2 (I \ L[j].1) → i = j)

/-! ## `lem:first-pieces`, `lem:heavy-containers`, `prop:containers` -/

/-- **`lem:first-pieces`.** For a `0/1` matrix over a field with linearly ordered rows, the
first rows with entry `1` of the columns (columns with a one) are at most `rank M` many. -/
def LemFirstPieces : Prop :=
  ∀ (P K F : Type) [Fintype P] [Fintype K] [DecidableEq K] [LinearOrder P] [Field F]
    [DecidableEq F] (M : Matrix P K F), (∀ i j, M i j = 0 ∨ M i j = 1) →
    ((univ.filter fun c : K => ∃ i, M i c = 1).image
        fun c => (univ.filter fun i => M i c = 1).min).card ≤ M.rank

section Heavy

variable {α : Type} [DecidableEq α]

/-- `𝒜_Y = {A ∈ 𝒜 : Y ⊆ A}`. -/
def aY (𝒜 : Finset (Finset α)) (Y : Finset α) : Finset (Finset α) := 𝒜.filter fun A => Y ⊆ A

open Classical in
/-- The heavy elements `H_Y = {u ∈ U : |𝒜_{Y ∪ {u}}| ≥ |𝒜_Y|/d}`. -/
noncomputable def heavy (U : Finset α) (𝒜 : Finset (Finset α)) (d : ℝ) (Y : Finset α) :
    Finset α :=
  U.filter fun u => ((aY 𝒜 Y).card : ℝ) / d ≤ (aY 𝒜 (insert u Y)).card

end Heavy

/-- **`lem:heavy-containers`.** `𝒜` a family of `ℓ`-subsets of `U` with `|𝒜| ≤ d^ℓ`.
(a) a set `S ⊆ U` with `|S| ≥ ℓ` all of whose `ℓ`-subsets lie in `𝒜` is contained in `H_Y` for
some `Y ⊆ S`, `|Y| < ℓ` (and then `𝒜_Y ≠ ∅`); (b) if `𝒜_Y ≠ ∅` then
`|H_Y ∩ T| ≤ d max_{A ∈ 𝒜_Y} |A ∩ T|` for every `T`, and `|H_Y| ≤ ℓ d`. -/
def LemHeavyContainers : Prop :=
  ∀ {α : Type} [DecidableEq α] (U : Finset α) (ℓ : ℕ) (d : ℝ) (𝒜 : Finset (Finset α)),
    1 ≤ ℓ → 1 ≤ d → (∀ A ∈ 𝒜, A ⊆ U ∧ A.card = ℓ) → (𝒜.card : ℝ) ≤ d ^ ℓ →
    (∀ S ⊆ U, ℓ ≤ S.card → (∀ A ⊆ S, A.card = ℓ → A ∈ 𝒜) →
      ∃ Y ⊆ S, Y.card < ℓ ∧ (aY 𝒜 Y).Nonempty ∧ S ⊆ heavy U 𝒜 d Y) ∧
    (∀ Y : Finset α, (aY 𝒜 Y).Nonempty →
      (∀ T : Finset α, ((heavy U 𝒜 d Y ∩ T).card : ℝ) ≤
          d * ((aY 𝒜 Y).sup fun A => (A ∩ T).card)) ∧
      ((heavy U 𝒜 d Y).card : ℝ) ≤ ℓ * d)

/-- **`prop:containers`** (the containers; the listing with `d^{2ℓ}|U|^{O(1)}` oracle steps is
phase 2): for a downward-closed `𝒮` of subsets of `U`, `ℓ ≥ 1`, `d ≥ 1` with
`|𝒮_{≤ℓ}| < d^ℓ`, fewer than `d^ℓ` subsets of `U` contain every member of `𝒮` and satisfy
`|C ∩ T| ≤ d max_{S ∈ 𝒮_{≤ℓ}} |S ∩ T|` for every `T`, and `|C| ≤ ℓ d`. -/
def PropContainers : Prop :=
  ∀ {α : Type} [DecidableEq α] (U : Finset α) (𝒮 : Finset (Finset α)) (ℓ : ℕ) (d : ℝ),
    (∀ S ∈ 𝒮, S ⊆ U) → (∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮) → 1 ≤ ℓ → 1 ≤ d →
    ((𝒮.filter fun S => S.card ≤ ℓ).card : ℝ) < d ^ ℓ →
    ∃ 𝒞 : Finset (Finset α), (𝒞.card : ℝ) < d ^ ℓ ∧ (∀ S ∈ 𝒮, ∃ C ∈ 𝒞, S ⊆ C) ∧
      ∀ C ∈ 𝒞, C ⊆ U ∧ (C.card : ℝ) ≤ ℓ * d ∧
        ∀ T : Finset α, ((C ∩ T).card : ℝ) ≤
          d * ((𝒮.filter fun S => S.card ≤ ℓ).sup fun S => (S ∩ T).card)

/-! ## Universal hashing and `lem:lopsided` -/

/-- The least prime greater than `n`. -/
def leastPrimeAbove (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (n + 1))

/-- The pairs `(θ, θ')`, `1 ≤ θ ≤ P − 1`, `0 ≤ θ' ≤ P − 1`, `P` the least prime `> n`: the
entries of `𝓗_{n,N}` (for every `N`). -/
def hashList (n : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (leastPrimeAbove n - 1)).flatMap fun θ =>
    (List.range (leastPrimeAbove n)).map fun θ' => (θ, θ')

/-- The entry `h = (θ, θ')` of `𝓗_{n,N}`: `v ↦ 1 + ((θ v + θ') mod P) mod N`. -/
def hashApply (n N : ℕ) (h : ℕ × ℕ) (v : ℕ) : ℕ :=
  1 + ((h.1 * v + h.2) % leastPrimeAbove n) % N

/-- **The hash list `𝓗_{n,N}` is universal** (paragraph before `lem:lopsided`): fewer than `4n²`
entries, and two distinct elements of `[n]` collide under at most `|𝓗_{n,N}|/N` of them. -/
def HashUniversal : Prop :=
  ∀ n N : ℕ, 1 ≤ n → 1 ≤ N → (hashList n).length < 4 * n ^ 2 ∧
    ∀ v v', v ∈ Icc 1 n → v' ∈ Icc 1 n → v ≠ v' →
      ((hashList n).filter fun h => hashApply n N h v = hashApply n N h v').length * N ≤
        (hashList n).length

/-- `(a, c)`-lopsided universal: for disjoint `X, Y ⊆ [N]` with `|X| ≤ a`, `|Y| ≤ c` some entry
`g` has `X ⊆ g` and `g ∩ Y = ∅`. -/
def IsLopsided (N a c : ℕ) (L : List (Finset ℕ)) : Prop :=
  ∀ X Y : Finset ℕ, X ⊆ Icc 1 N → Y ⊆ Icc 1 N → Disjoint X Y → X.card ≤ a → Y.card ≤ c →
    ∃ g ∈ L, X ⊆ g ∧ Disjoint g Y

/-- **`lem:lopsided`** (the list; writing it out is phase 2): an `(a, c)`-lopsided universal list
of at most `16 N⁴ (16 e c/a)^a` subsets of `[N]`. -/
def LemLopsided : Prop :=
  ∀ N a c : ℕ, 1 ≤ N → 1 ≤ a → a ≤ c →
    ∃ L : List (Finset ℕ), (∀ g ∈ L, g ⊆ Icc 1 N) ∧
      (L.length : ℝ) ≤ 16 * (N : ℝ) ^ 4 * (16 * Real.exp 1 * c / a) ^ a ∧ IsLopsided N a c L

/-! ## Phase 1: all statements -/

/-- The phase-1 statements. -/
def Phase1 : Prop :=
  LemPartition ∧ ThmCamposSamotijA ∧ PropHypergraphSparsify ∧ LemFirstPieces ∧
    LemHeavyContainers ∧ PropContainers ∧ HashUniversal ∧ LemLopsided

/-! ## Phase 2 targets (stated, not assembled) -/

/-- A list of nonempty sets `A_0, …, A_{m−1} ⊆ [n]` with weights `≤ W` (the notation before
`lem:preferred-packing`). -/
structure SPInst where
  n : ℕ
  W : ℕ
  sets : List (List ℕ)
  wt : List ℕ

namespace SPInst

variable (I : SPInst)

/-- The number of sets. -/
def m : ℕ := I.sets.length

/-- The set with index `i`. -/
def setOf (i : ℕ) : Finset ℕ := (I.sets.getD i []).toFinset

/-- The weight of the set with index `i`. -/
def wtOf (i : ℕ) : ℕ := I.wt.getD i 0

/-- One weight `≤ W` per set; every set nonempty, of at most `d` elements, inside `[n]`. -/
def WellFormed (d : ℕ) : Prop :=
  I.wt.length = I.sets.length ∧ (∀ w ∈ I.wt, w ≤ I.W) ∧
    ∀ A ∈ I.sets, A ≠ [] ∧ A.toFinset.card ≤ d ∧ ∀ v ∈ A, 1 ≤ v ∧ v ≤ I.n

/-- A packing in `g`: indices `< m` of pairwise disjoint sets contained in `g`. -/
def IsPackIn (g F : Finset ℕ) : Prop :=
  (∀ i ∈ F, i < I.m ∧ I.setOf i ⊆ g) ∧ (F : Set ℕ).PairwiseDisjoint I.setOf

/-- `ω(F) = Σ_{i ∈ F} (2^m wt_i + 2^{m−1−i})`. -/
def omega (F : Finset ℕ) : ℕ := ∑ i ∈ F, (2 ^ I.m * I.wtOf i + 2 ^ (I.m - 1 - i))

/-- The weight of a set of indices. -/
def weight (F : Finset ℕ) : ℕ := ∑ i ∈ F, I.wtOf i

/-- `F` is the preferred `ρ`-packing in `g`. -/
def IsPreferred (ρ : ℕ) (g F : Finset ℕ) : Prop :=
  I.IsPackIn g F ∧ F.card = ρ ∧ ∀ F', I.IsPackIn g F' → F'.card = ρ → I.omega F' ≤ I.omega F

/-- The description as a list of numbers. -/
def nats : List ℕ :=
  [I.n, I.W, I.sets.length] ++ (I.sets.map fun A => A.length :: A).flatten ++ I.wt

end SPInst

/-- An optional list: `[]` for `none`, `true` followed by `encNats` for `some`. -/
def optListWord : Option (List ℕ) → List Bool
  | none => []
  | some l => true :: encNats l

/-- **`lem:preferred-packing`** (phase 2): one machine computes, from `d`, `ρ ≥ 1`, `g` and the
instance, the preferred `ρ`-packing in `g` (as its increasing list of indices) or reports that no
`ρ`-packing in `g` exists, in time `c (n+2)^{c(1 + log₂ ρ)} 2^{c d ρ} (n + |input| + 1)^e` and
space `c (n + |input| + 1)^e`.
Wording of the paper: `d` is the bound on the set sizes fixed in the text before the lemma (not
bound in the statement), the input size is `|I| ≥ n + m`, and the statements of that text also hold
for lists of subsets of another ground set `[N]`, with `N` in place of `n` (here the ground set is
`[n]`; `N` is the name of the ground set, so the case is covered by renaming).
Quantifier order: the machine `M` and the constants `c`, `e` come first and are uniform in
`d`, `ρ`, `g` and the instance (the paper's `O(·)` do not depend on `d` or `ρ`). The paper's
proof first reduces to `ρ ≤ min(n, m)` (otherwise no `ρ`-packing exists) and replaces `d` by
`min(d, n)`; the statement makes neither assumption, so the machine does these reductions
itself. -/
def LemPreferredPackingTM : Prop :=
  ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
    (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
    Function.Injective enc ∧
    ∀ (d ρ : ℕ) (g : List ℕ) (I : SPInst), 1 ≤ d → 1 ≤ ρ → I.WellFormed d →
      ∃ o : Option (List ℕ),
        (o = none ↔ ∀ F, I.IsPackIn g.toFinset F → F.card ≠ ρ) ∧
        (∀ l, o = some l → l.Pairwise (· < ·) ∧ I.IsPreferred ρ g.toFinset l.toFinset) ∧
        OutputsWithinTimeSpace M ((encNats (d :: ρ :: g.length :: g ++ I.nats)).map enc)
          ((optListWord o).map enc)
          (c * (I.n + 2) ^ (c * (1 + Nat.log 2 ρ)) * 2 ^ (c * d * ρ) *
            (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1) ^ e)
          (c * (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1) ^ e)

/-- **`prop:packing-sparsify`** (phase 2): for `1 ≤ ρ`, `log₂(dj) ≤ ρ ≤ j/2`, there is a list
`out` of subsets of `[m]` (duplicate-free lists of indices) of size `< 2^{c₀ d} ρ (j/ρ)^d`, at most
`c ⌈2^{c₀ d ρ log₂(j/ρ)}⌉ (n + |input| + 1)^e` of them, one of which contains a `j`-packing of
largest weight if a `j`-packing exists; one machine, given `d, j, ρ`, an index `i` and the
instance, writes the `i`-th set of `out` (or `[]` if `i ≥ |out|`) in time
`c ⌈2^{c₀ d ρ log₂(j/ρ)}⌉ (n + |input| + 1)^e` and space `c (n + |input| + 1)^e`.
Wording of the paper: `d` is fixed by the text before the statement (the bound on the set sizes),
the input size is `|I| ≥ n + m`, and the statement also holds for lists of subsets of another
ground set `[N]`, with `N` in place of `n` (here the ground set is `[n]`; covered by renaming).
Indexed access stands for the paper's "outputs each set when it is listed": the space of a
single-tape run includes its output, and the whole list is not of polynomial length.
Quantifier order: `c₀` first, then the machine `M` and `c`, `e`, uniform in `d`, `j`, `ρ` and the
instance; then, for each input, the list `out`, and the machine answers every index `i`. The
paper's proof replaces `d` by `min(d, n)` and assumes `j ≤ m` (otherwise no `j`-packing exists,
and the third clause is vacuous); the statement makes neither assumption. -/
def PropPackingSparsifyTM : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ (d j ρ : ℕ) (I : SPInst), 1 ≤ d → 1 ≤ ρ → I.WellFormed d →
        Real.logb 2 ((d : ℝ) * j) ≤ ρ → 2 * ρ ≤ j →
        ∃ out : List (List ℕ),
          (out.length : ℝ) ≤ c * ⌈(2 : ℝ) ^ (c₀ * d * ρ * Real.logb 2 ((j : ℝ) / ρ))⌉₊ *
              (I.n + (encNats (d :: j :: ρ :: I.nats)).length + 1) ^ e ∧
          (∀ s ∈ out, s.Nodup ∧ (∀ i ∈ s, i < I.m) ∧
            (s.length : ℝ) < (2 : ℝ) ^ (c₀ * d) * ρ * ((j : ℝ) / ρ) ^ d) ∧
          ((∃ F, I.IsPackIn (Icc 1 I.n) F ∧ F.card = j) →
            ∃ s ∈ out, ∃ F ⊆ s.toFinset, I.IsPackIn (Icc 1 I.n) F ∧ F.card = j ∧
              ∀ F', I.IsPackIn (Icc 1 I.n) F' → F'.card = j → I.weight F' ≤ I.weight F) ∧
          ∀ i : ℕ,
            OutputsWithinTimeSpace M ((encNats (d :: j :: ρ :: i :: I.nats)).map enc)
              ((optListWord out[i]?).map enc)
              (c * ⌈(2 : ℝ) ^ (c₀ * d * ρ * Real.logb 2 ((j : ℝ) / ρ))⌉₊ *
                (I.n + (encNats (d :: j :: ρ :: i :: I.nats)).length + 1) ^ e)
              (c * (I.n + (encNats (d :: j :: ρ :: i :: I.nats)).length + 1) ^ e)

open RingCSPSpecCont in
/-- `thm:packing`, packing part, time AND space `c (|input| + 1)^e` (phase 2). -/
def ThmPackingPackSpace : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : PackInst, I.WellFormed → (∀ i < I.m, (I.setOf i).card ≤ d) →
        ∃ w : ℕ, IsMax w I.IsPacking I.weight ∧
          OutputsWithinTimeSpace M ((encNats I.nats).map enc) ((natWord w).map enc)
            (pkBound c₀ d c e I.k I.W (encNats I.nats).length)
            (c * ((encNats I.nats).length + 1) ^ e)

open RingCSPSpecCont in
/-- `thm:packing`, coverage part, time AND space `c (|input| + 1)^e` (phase 2). -/
def ThmPackingCoverSpace : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : CovInst, I.WellFormed → (∀ i < I.m, (I.setOf i).card ≤ d) →
        ∃ w : ℕ, IsMax w I.Feasible I.value ∧
          OutputsWithinTimeSpace M ((encNats I.nats).map enc) ((natWord w).map enc)
            (pkBound c₀ d c e I.k I.W (encNats I.nats).length)
            (c * ((encNats I.nats).length + 1) ^ e)

/-- **`thm:packing`** with its space bound (phase 2). Quantifier order (both parts): `d` first,
then `c₀`, the machine and `c`, `e` (depending on `d`, as the paper's `O_d(1)`), uniform in the
instance; the bounds are those of `RingCSPSpecCont.ThmPacking` (`pkBound`) plus the space
`c (|input| + 1)^e`, independent of `W` (to be confirmed for phase 2d, see the header). -/
def ThmPackingSpace : Prop := ThmPackingPackSpace ∧ ThmPackingCoverSpace

/-- The space statement implies the time statement of `RingCSPSpecCont` (phase-2 target). -/
def ImpliesPackingSpace : Prop := ThmPackingSpace → RingCSPSpecCont.ThmPacking

end RingCSPSpecSparsify
