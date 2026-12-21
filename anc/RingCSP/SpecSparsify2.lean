/-
Ring CSP paper, Lean specification, phase 2 of the sparsification section: the cost statements of
`sec:sparsification` and of the packing part of `sec:weighted-problems` that `RingCSPSpecSparsify.lean`
does not state (statements only, no proofs).

**Convention for all bounds.** Every bound in a parameter (`N^{O(k)}`, `|U|^{O(1)}`,
`(N+c)^{O(1)}`, …) is in the *value* of the parameter, as in the paper's `|U|^{O(1)}`, and inputs
are in binary (`encNats`); the sizes `|input|` and `Groundwork.size` are lengths of binary
encodings.

`LemPreferredPackingTM`, `PropPackingSparsifyTM`, `ThmPackingSpace` and `ImpliesPackingSpace`
were checked against the paper and against the machinery of the development
(see below). None of them is false or unprovable as stated, so none is restated
here; `Sparse2Targets` below collects them with `LemLopsidedTM` only. `PropHypergraphSparsifyTM`,
`PropContainersListing` and `LemLemmaAFromHS` are targets of the phases 2e and 2f, not yet
assembled, and are not part of `Sparse2Targets`. In particular the space bound
`c (|input| + 1)^e` of `ThmPackingSpace`, independent of `W`, is achievable: the per-family Ring
CSP is evaluated one coefficient at a time by the W-free engine `engPtM` of `RingCSP/WFree/`
(Teichmüller points over `ℤ/q^K`, ring elements of `K · size q = poly(n', log W)` bits), whose
time is polynomial in `W` (allowed by `pkBound`) and whose space is polynomial in `n'` and
`log W`. The Galois-ring engine of `RingCSP/SpaceLogW/` is not needed.

## What the paper says (the claims stated here)

* `lem:lopsided`, second half: the list `𝓛_{N,a,c}` "can be written out in time
  `(N+c)^{O(1)} 2^{O(a)} (c/a)^a` and space `(N+c)^{O(1)}`".
* `prop:hypergraph-sparsify`, the cost: the pairs are listed "in time `2^{ε(N+k)} N^{O(k)}`"
  (each run of either query rule of the proof takes time `N^{O(k)}`). The paper states no space
  bound.
* `prop:containers`, the listing: "They can be listed with `𝖽^{2ℓ}|U|^{O(1)}` steps, where a call
  of a membership oracle for `𝒮_{≤ℓ}` counts as one step, and in space `|U|^{O(1)}` apart from
  the calls."
* The paragraph after `prop:hypergraph-sparsify` (in `sec:sparsify-clauses`): for a `k`-CNF on
  `n` variables, `prop:hypergraph-sparsify` with `ε/2` on the hypergraph of literals gives at most
  `2^{εn} 2^k` formulas whose sets of satisfying assignments partition that of the input, each with
  at most `n + 3γn` clauses (`γ` of `ε/2`) and each variable in at most `2Δ + 1` clauses; for
  `n < k`, the input formula itself. This is `lem:lemmaA` (time `2^{εn}(n/ε)^{O_k(1)}`,
  `ε ∈ {2^{-1}, 2^{-2}, …}`) with the weaker occurrence bound.

## What is stated here

| Paper | `Prop` | Model |
|---|---|---|
| `lem:lopsided` (writing out) | `LemLopsidedTM` | one single-tape machine, indexed access to the list |
| `prop:hypergraph-sparsify` (time) | `PropHypergraphSparsifyTM` | one step machine (polynomial-time steps), indexed access; target of 2e |
| `prop:containers` (listing) | `PropContainersListing` | one query machine, indexed access, oracle calls counted; target of 2e |
| derivation of `lem:lemmaA` in `sec:sparsify-clauses` | `LemLemmaAFromHS` | per `k`, one step machine, indexed access; target of 2f |

## Deviations

1. Indexed access (`LemLopsidedTM`, `PropContainersListing`), as in `PropPackingSparsifyTM`:
   the space of a single-tape run includes its output, and the lists are not of polynomial length;
   "written out one at a time" becomes "the `i`-th entry on input `i`". The listed sets are
   increasing lists; `[]` (`optListWord none`) past the end. The same indexed access is used for
   `PropHypergraphSparsifyTM` (the `i`-th pair) and `LemLemmaAFromHS` (the `i`-th CNF), with the
   empty output past the end (`hsPairNats none = []`, `cnfOptNats n none = []`; the encodings of
   existing entries are nonempty).
2. `LemLopsidedTM`: the list is existential (with the bounds and the lopsided property of
   `LemLopsided`), the machine writes its entries; the time `(N+c)^{O(1)} 2^{O(a)} (c/a)^a` is
   `C ⌈2^{C a (1 + log₂(c/a))}⌉ (N + c + |input| + 1)^e`, that is `(c/a)^{O(a)}` in place of
   `(c/a)^a`: the single-tape machines of this development simulate a step machine in time
   quadratic in its number of steps (`stepped_singleTape_space`), so an exponent `1` on an
   exponential factor is not available for Turing machines; the step machine has the
   paper's count. The space is `C (N + c + |input| + 1)^e` (`N`, `c` as values: the entries are
   subsets of `[N]`, and `c` is a range of the hash).
3. `PropHypergraphSparsifyTM`: the ground set is `{0, …, N − 1}` (`Fin N`); `ε = 1/s` for an
   integer `s ≥ 1` in the input (the paper: real `ε ∈ (0, 1]`; the machine cannot read reals); the
   machine is uniform in `k` and `s`; `N^{O(k)}` is `c (N + |input| + 2)^{c₁ k}` with `c₁`
   absolute. Indexed access: on input `N, k, s, i` and `H` the machine writes the `i`-th pair
   (`hsPairNats`, `hgNats` for the hypergraph, edges length-prefixed), the empty word past the end.
   The time is the number of steps of a step machine with polynomial-time steps
   (`Groundwork.IsPolyT`), at most `c ⌈2^{(N+k)/s}⌉ (N + |input| + 2)^{c₁ k}`: the factor
   `2^{ε(N+k)}` has exponent `1`, which a single-tape machine of this development does not give
   (deviation 2). The states have size at most `c (N + |input| + 2)^{c₁ k}`, polynomial, with no
   exponential factor: this space clause is an added strengthening (the paper states no space
   bound), and it is what makes the bridge usable. By `stepped_singleTape_space` (time
   `C (q (T+1) (len + S + 1)^q + len + 1)^2`, with `T` the steps and `S` the state bound of the step
   machine) a Turing machine follows with time `C ⌈2^{2(N+k)/s}⌉ (N + |input| + 2)^{c₂ k}` and space
   `C (N + |input| + 2)^{c₂ k}`, that is the exponential factor squared and `c₂` an absolute
   constant multiple of `c₁`; this is not stated as a `Prop` here. The output sets `x.1` and the
   edges in `x.2` may contain duplicates (`E.toFinset` is what is constrained; harmless, since only
   the sets of vertices matter), and `x.2` may list an edge twice.
4. `PropContainersListing`: the query machine of `QueryMachines`; the oracle answers `mem` on
   every list of length `≤ ℓ` with all entries `< u` (any order, duplicates allowed;
   `U = {0, …, u − 1}`), and a query outside this domain means that there is no run (the
   oracle function is `none` there); `𝖽 = dn/dd` rational with `1 ≤ dd ≤ dn` (as the paper:
   `𝖽 ≥ 1` rational); steps `own + |queries| ≤ c ⌈𝖽^{2ℓ}⌉ (u + 2)^c`; "space `|U|^{O(1)}` apart
   from the calls": all states of size `≤ c (u + size ℓ + size dn + size dd + size i + 2)^c`
   (`size` of the numbers in the input, `ℓ` included); `IsPolyQ` makes a step polynomial time.
5. `LemLemmaAFromHS`: the CNF model of `RingCSPSpecOaiSparsify` (variables `< n`, assignments
   `ℕ → Bool`); `ε = 2^{-t}`, `t ≥ 1`. The construction behind it (the paragraph after
   `prop:hypergraph-sparsify`): the literal hypergraph of a `k`-CNF has the `2n` literals as
   vertices and as edges the sets of literals of the clauses and the pairs `{x, ¬x}`; an assignment
   is identified with the set of literals it makes false, so the satisfying assignments are the
   independent sets that contain one literal of each pair. For each pair `(S', H')` of
   `prop:hypergraph-sparsify` (with `ε/2`) the formula has a unit clause `¬ℓ` for every `ℓ ∈ S'` and
   the clause `⋁E` for every edge `E` of `H'` without two complementary literals (the other edges
   are dropped: no assignment makes two complementary literals false). Duplicate clauses may occur
   (harmless). Further: the clause bound is `(1 + 3γ) n + 3^k` and the occurrence
   bound `2Δ + 1 + 3^k` with `γ = hsGamma k (ε/2)`, `Δ = hsDelta k (ε/2)` (the term `3^k` covers
   the case `n < k`, where the paper takes the input formula, deduplicated); the number of formulas
   is at most `2^{εn} 2^k`; steps `c ⌈2^{εn}⌉ (2^t n + |input| + 1)^e` (`(n/ε)^{O_k(1)}`) of a
   step machine with polynomial-time steps, as in deviation 3, and indexed access as there: on input
   `t, i` and the formula the machine writes the `i`-th formula (`cnfOptNats`), with states of size
   at most `c (2^t n + |input| + 1)^e`, polynomial and without the factor `⌈2^{εn}⌉` (an added
   strengthening, as in deviation 3; the Turing form follows in the same way, with the exponential
   factor squared); one machine per `k`.
-/
module

public import RingCSP.SpecSparsify
public import RingCSP.SpecOaiSparsify
public import QueryMachines.Kernel

@[expose] public section

namespace RingCSPSpecSparsify2

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify

/-! ## `lem:lopsided`: writing out -/

/-- **`lem:lopsided`, writing out** (deviations 1, 2): there is an `(a, c)`-lopsided list of at
most `16 N⁴ (16 e c/a)^a` subsets of `[N]`, and one machine, given `N, a, c` and an index `i`,
writes the `i`-th entry (increasing) or `[]` past the end, in time
`C ⌈2^{C a (1 + log₂(c/a))}⌉ (N + c + |input| + 1)^e` and space `C (N + c + |input| + 1)^e`. The machine
and `C`, `e` come first, uniform in `N`, `a`, `c`, `i`. -/
def LemLopsidedTM : Prop :=
  ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
    (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (C e : ℕ),
    Function.Injective enc ∧
    ∀ N a c : ℕ, 1 ≤ N → 1 ≤ a → a ≤ c →
      ∃ L : List (Finset ℕ), (∀ g ∈ L, g ⊆ Icc 1 N) ∧
        (L.length : ℝ) ≤ 16 * (N : ℝ) ^ 4 * (16 * Real.exp 1 * c / a) ^ a ∧ IsLopsided N a c L ∧
        ∀ i : ℕ,
          OutputsWithinTimeSpace M ((encNats [N, a, c, i]).map enc)
            ((optListWord ((L[i]?).map fun g => g.sort (· ≤ ·))).map enc)
            (C * ⌈(2 : ℝ) ^ (C * a * (1 + Real.logb 2 ((c : ℝ) / a)))⌉₊ *
              (N + c + (encNats [N, a, c, i]).length + 1) ^ e)
            (C * (N + c + (encNats [N, a, c, i]).length + 1) ^ e)

/-! ## `prop:hypergraph-sparsify`: the running time -/

/-- A hypergraph on `{0, …, N − 1}` as a list of numbers: the number of edges, then each edge
length-prefixed. -/
def hgNats (H : List (List ℕ)) : List ℕ := H.length :: (H.map fun E => E.length :: E).flatten

/-- The `i`-th output of `prop:hypergraph-sparsify` as numbers: `[]` past the end, else
`|S'|`, `S'`, `hgNats H'` for the pair `(S', H')`. -/
def hsPairNats : Option (List ℕ × List (List ℕ)) → List ℕ
  | none => []
  | some x => (x.1.length :: x.1) ++ hgNats x.2

/-- **`prop:hypergraph-sparsify`, with the running time** (deviation 3): one machine, given `N`,
`k ≥ 2`, `s ≥ 1` (`ε = 1/s`), an index `i` and a hypergraph on `{0, …, N − 1}` with nonempty edges
of at most `k` elements, writes the `i`-th pair of a list of pairs with the properties of
`PropHypergraphSparsify` for `ε = 1/s` (the empty word past the end), within
`c ⌈2^{(N+k)/s}⌉ (N + |input| + 2)^{c₁ k}` steps of a step machine with polynomial-time steps, on
states of size at most `c (N + |input| + 2)^{c₁ k}`, without the exponential factor (an added
strengthening: the paper states no space bound). Quantifier order: `c₁` first (the absolute
constant of `N^{O(k)}`), then the machine and `c`, uniform in `N`, `k`, `s`, `H`; then the list,
and the machine answers every index `i`. -/
def PropHypergraphSparsifyTM : Prop :=
  ∃ c₁ : ℕ, ∃ (M : Groundwork.Stepped (List Bool) (List Bool)) (c : ℕ), Nonempty (Groundwork.IsPolyT M) ∧
    ∀ (N k s : ℕ) (H : List (List ℕ)), 2 ≤ k → 1 ≤ s →
      (∀ E ∈ H, E ≠ [] ∧ E.toFinset.card ≤ k ∧ ∀ v ∈ E, v < N) →
      ∃ L : List (List ℕ × List (List ℕ)),
        (L.length : ℝ) ≤ (2 : ℝ) ^ ((N + k : ℝ) / s) ∧
        (∀ x ∈ L, (∀ v ∈ x.1, v < N) ∧
          (∀ E ∈ x.2, E ≠ [] ∧ E.toFinset.card ≤ k ∧ (∀ v ∈ E, v < N) ∧
            Disjoint E.toFinset x.1.toFinset) ∧
          (x.2.length : ℝ) ≤ hsGamma k (1 / (s : ℝ)) * (N + k) ∧
          ∀ v, (x.2.filter fun E => v ∈ E).length ≤ hsDelta k (1 / (s : ℝ))) ∧
        (∀ I : Finset ℕ, I ⊆ range N →
          ((∀ E ∈ H, ¬ E.toFinset ⊆ I) ↔
            ∃ x ∈ L, x.1.toFinset ⊆ I ∧ ∀ E ∈ x.2, ¬ E.toFinset ⊆ I \ x.1.toFinset)) ∧
        (∀ (I : Finset ℕ) (i j : ℕ) (hi : i < L.length) (hj : j < L.length), I ⊆ range N →
          L[i].1.toFinset ⊆ I → (∀ E ∈ L[i].2, ¬ E.toFinset ⊆ I \ L[i].1.toFinset) →
          L[j].1.toFinset ⊆ I → (∀ E ∈ L[j].2, ¬ E.toFinset ⊆ I \ L[j].1.toFinset) → i = j) ∧
        ∀ i : ℕ, ∃ t S : ℕ,
          M.Runs (encNats (N :: k :: s :: i :: hgNats H)) t S (encNats (hsPairNats L[i]?)) ∧
          t ≤ c * ⌈(2 : ℝ) ^ ((N + k : ℝ) / s)⌉₊ *
            (N + (encNats (N :: k :: s :: i :: hgNats H)).length + 2) ^ (c₁ * k) ∧
          S ≤ c * (N + (encNats (N :: k :: s :: i :: hgNats H)).length + 2) ^ (c₁ * k)

/-! ## `prop:containers`: the listing with a membership oracle -/

open QueryMachines in
/-- **`prop:containers`, the listing** (deviation 4): one query machine, given `u`, `ℓ`,
`𝖽 = dn/dd` and an index `i`, and a membership oracle for `𝒮_{≤ℓ}` (on lists of at most `ℓ`
numbers `< u`, any order; no run for other queries), returns the `i`-th container (increasing) or
`none` past the end, with at most `c ⌈𝖽^{2ℓ}⌉ (u + 2)^c` own steps and oracle calls, on states of
size `c (u + size ℓ + size dn + size dd + size i + 2)^c`; the containers have the properties of `PropContainers` for `U = {0, …, u − 1}`.
Quantifier order: the machine and `c` first, uniform in `u, ℓ, dn, dd, i` and `𝒮`. -/
def PropContainersListing : Prop :=
  ∃ (M : QueryMachine (List ℕ) Bool (ℕ × ℕ × ℕ × ℕ × ℕ) (Option (List ℕ))) (c : ℕ),
    Nonempty (QueryMachine.IsPolyQ M) ∧
    ∀ (u ℓ dn dd : ℕ) (𝒮 : Finset (Finset ℕ)), 1 ≤ ℓ → 1 ≤ dd → dd ≤ dn →
      (∀ S ∈ 𝒮, S ⊆ range u) → (∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮) →
      ((𝒮.filter fun S => S.card ≤ ℓ).card : ℝ) < ((dn : ℝ) / dd) ^ ℓ →
      ∃ Cs : List (Finset ℕ), (Cs.length : ℝ) < ((dn : ℝ) / dd) ^ ℓ ∧
        (∀ S ∈ 𝒮, ∃ C ∈ Cs, S ⊆ C) ∧
        (∀ C ∈ Cs, C ⊆ range u ∧ (C.card : ℝ) ≤ ℓ * ((dn : ℝ) / dd) ∧
          ∀ T : Finset ℕ, ((C ∩ T).card : ℝ) ≤
            (dn : ℝ) / dd * ((𝒮.filter fun S => S.card ≤ ℓ).sup fun S => (S ∩ T).card)) ∧
        ∀ i : ℕ, ∃ (own S : ℕ) (Qs : List (List ℕ)),
          M.Runs (fun q => if q.length ≤ ℓ ∧ (∀ y ∈ q, y < u) then some (decide (q.toFinset ∈ 𝒮))
              else none)
            (u, ℓ, dn, dd, i) own Qs S ((Cs[i]?).map fun C => C.sort (· ≤ ·)) ∧
          ((own + Qs.length : ℕ) : ℝ) ≤ c * ⌈((dn : ℝ) / dd) ^ (2 * ℓ)⌉₊ * ((u : ℝ) + 2) ^ c ∧
          S ≤ c * (u + Groundwork.size ℓ + Groundwork.size dn + Groundwork.size dd +
            Groundwork.size i + 2) ^ c

/-! ## `lem:lemmaA` from `prop:hypergraph-sparsify` (`sec:sparsify-clauses`) -/

open RingCSPSpecOaiSparsify in
/-- The `i`-th output of `lem:lemmaA` as numbers: `[]` past the end, else `cnfNats n G`. -/
def cnfOptNats (n : ℕ) : Option CNF → List ℕ
  | none => []
  | some G => cnfNats n G

open RingCSPSpecOaiSparsify in
/-- **`lem:lemmaA` with the weaker occurrence bound, from `prop:hypergraph-sparsify`** (the
paragraph after it; deviation 5): for `k ≥ 2`, one machine, given `t ≥ 1` (`ε = 2^{-t}`), an index
`i` and a `k`-CNF on `n ≥ 1` variables, writes the `i`-th of at most `2^{εn} 2^k` `k`-CNFs on the
same variables (the empty word past the end) whose sets of satisfying assignments partition that of
the input, each with at most `(1 + 3γ) n + 3^k` clauses and each variable in at most
`2Δ + 1 + 3^k` clauses (`γ`, `Δ` of `ε/2`), within `c ⌈2^{εn}⌉ (2^t n + |input| + 1)^e` steps of a
step machine with polynomial-time steps, on states of size at most `c (2^t n + |input| + 1)^e`
(without the exponential factor; deviation 5). -/
def LemLemmaAFromHS : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∃ (M : Groundwork.Stepped (List Bool) (List Bool)) (c e : ℕ), Nonempty (Groundwork.IsPolyT M) ∧
      ∀ (n t : ℕ) (F : CNF), 1 ≤ n → 1 ≤ t → OnVars n F → IsK k F →
        ∃ Fs : List CNF,
          (Fs.length : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 ^ t) * 2 ^ k ∧
          (∀ G ∈ Fs, OnVars n G ∧ IsK k G ∧
            (G.length : ℝ) ≤ (1 + 3 * hsGamma k (1 / (2 : ℝ) ^ (t + 1))) * n + 3 ^ k ∧
            ∀ v, occ G v ≤ 2 * hsDelta k (1 / (2 : ℝ) ^ (t + 1)) + 1 + 3 ^ k) ∧
          (∀ a : ℕ → Bool, Sat a F ↔ ∃ G ∈ Fs, Sat a G) ∧
          (∀ (a : ℕ → Bool) (i j : ℕ) (hi : i < Fs.length) (hj : j < Fs.length),
            Sat a Fs[i] → Sat a Fs[j] → i = j) ∧
          ∀ i : ℕ, ∃ T S : ℕ,
            M.Runs (encNats (t :: i :: cnfNats n F)) T S (encNats (cnfOptNats n Fs[i]?)) ∧
            T ≤ c * ⌈(2 : ℝ) ^ ((n : ℝ) / 2 ^ t)⌉₊ *
              (2 ^ t * n + (encNats (t :: i :: cnfNats n F)).length + 1) ^ e ∧
            S ≤ c * (2 ^ t * n + (encNats (t :: i :: cnfNats n F)).length + 1) ^ e

/-- The statements that the proofs (phases 2a–2d) prove: the writing out of
`lem:lopsided`, `lem:preferred-packing`, `prop:packing-sparsify`, `thm:packing` with its space
bound, and the implication to the time statement of `RingCSPSpecCont`. -/
def Sparse2Targets : Prop :=
  LemLopsidedTM ∧ LemPreferredPackingTM ∧ PropPackingSparsifyTM ∧ ThmPackingSpace ∧
    ImpliesPackingSpace

end RingCSPSpecSparsify2
