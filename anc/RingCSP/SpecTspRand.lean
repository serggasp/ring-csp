/-
Ring CSP paper, Lean specification: `prop:tsp-randomised` (randomised travelling salesperson), on
single-tape Turing machines (statements only, no proofs).

## What the paper says

`prop:tsp-randomised`: let `G` be a digraph on `n` vertices with arc weights in `{0, …, W}`.
The least weight of a Hamiltonian cycle of `G`, or `∞` if there is none, can be computed with
one-sided error in time `2^{O(n log log n/√log n)} poly(W)` and space `poly(n, log W)`.
One-sided error (before `cor:parity-isolation`): a randomised algorithm computes an element of
`ℤ ∪ {∞}` with one-sided error if it returns an element of `ℤ ∪ {∞}` that is never less than the
one sought and equals it with probability at least `1/2`.

Proof (paper): containers `E_i` of `lem:cycle-containers` (`O(n log² n)` arcs), random weights
`wt'(e) ∈ {1, …, 2 m_i}`, `z = ⌈n^{1/3}⌉` groups, guesses `g_{p,q}`, blocks encoding
injectively sets of `g_{p,q}` (arc, colour) pairs, one constraint per group checking a coloured
cycle cover (colourings cancel the non-Hamiltonian covers modulo 2), exponent
`(2 n m_i + 1) wt(e) + wt'(e)`, `cor:large-constraints` with `A = 2`, `α = 1/4`, the isolation
lemma, and, for the space, one coefficient at a time over `𝔾_{2,1,β}` (`lem:space-w`).

## What is stated here

`PropTspRandomised`: there are `c₀ > 0`, a single-tape machine `M` with an injective
`enc : Bool → Γ`, and `c, e`, such that for every well-formed digraph `G` with `n ≥ 2` there is a
function `out` from the random choices to `Option ℕ` (`none` is `∞`) with, for EVERY choice `ρ`:
the run of `M` on the input `randWord G ρ` writes `optWord (out ρ)` within time
`c ⌈2^{c₀ τ(n)}⌉ (n + |input| + W + 1)^e`, `τ(n) = n log₂log₂(n+4)/√log₂(n+4)`, and space
`c (n + |input| + 1)^e` (the same run), and `out ρ` is never less than the least weight; and the
fraction of the choices `ρ` with `IsOptMin (out ρ)` (the least weight exactly, `none` iff there
is no Hamiltonian cycle) is at least `1/2`.

## Model

* Machine and costs: as `RingCSPSpecSpace3.ThmTspMinSpaceW` (Cslib `SingleTapeTM`, every step and
  every tape cell counted, `OutputsWithinTimeSpace`: one run bounds time and space; instances and
  `Digraph`, `WellFormed`, `IsHam`, `hamWt`, `optWord` of `RingCSPSpecCont`).
* Randomness: the random choices are a function `ρ : Fin m → Fin (2m)`, `m = |E|` (one number in
  `{0, …, 2m − 1}` for every arc, by its index in `G.arcs`), written after the instance on the
  input tape: `randWord G ρ = encNats (G.nats ++ [ρ 0, …, ρ (m−1)])`. The machine is
  deterministic; probabilities are the uniform counting measure on the `(2m)^m` choices
  (`RingCSPSpecParity.prob`, the measure of `cor:parity-isolation` with ground set of size `m`). This
  is the model of `RingCSPSpecParity.CorParityIsolation` (there `ω : Fin n → Fin (2n)` is read
  through the oracle); here the choices are part of the input word, so the time and space bounds
  hold for every choice and the input length counts them.
* One-sided error: `OneSidedTsp G o` says that `o = some w` implies a Hamiltonian cycle of weight
  `≤ w` (so `o` is never less than the least weight, and `o = none` is allowed). Success is
  `IsOptMin o G.IsHam G.hamWt`.

## Deviations from the paper

1. `O(·)` constants are explicit and absolute (`c₀` in the exponent, `c, e` in the polynomial
   factor and the space). The paper's `poly(W)` becomes `(n + |input| + W + 1)^e` (as in
   `RingCSPSpecCont.tspBound`; the input has `poly(n) + O(n² log W)` bits, `n` is written in binary).
   The constant `c₀` is free: the bridge from step machines to single-tape machines squares the
   step count, so a fixed constant would not be provable with the existing machinery.
2. Logarithms are binary and shifted by `4` (`τ(n) = n log₂log₂(n+4)/√log₂(n+4)`, the
   `rateLL` of `RingCSPSpecParity`): `log₂(n+4) ≥ 2`, so `log₂log₂(n+4) ≥ 1` and `τ(n) ≥ 0` is defined
   for every `n`, including `n ≤ 2`; asymptotically equal to the paper's rate.
3. Space `poly(n, log W)` is `c (n + |input| + 1)^e` (`RingCSPSpecSpace3.wfSpace`): `log W ≤ |input|`,
   `n` kept since it is binary. The input contains the random choices, `O(m log m)` bits, which
   is `poly(n)`.
4. `n ≥ 2` and simple digraphs (no loops, no parallel arcs: `WellFormed`), as in
   `RingCSPSpecCont.ThmTspMin`. Only `n = 0` is a real problem: the empty map on `Fin 0` is `IsHam`
   under the successor-function reading. For `n = 1` there are no loops, so the statement would
   be trivially true. Both are excluded for uniformity with the `thm:tsp` statements.
5. The random choices: one value in `{0, …, 2m − 1}` per arc of `G` (all `m` arcs), drawn once,
   instead of fresh values in `{1, …, 2 m_i}` for each container `E_i`. The isolation lemma is
   applied once, to the Hamiltonian cycles of least weight of `G` as subsets of the `m` arcs
   (`2m` values, probability `≥ 1 − m/(2m) = 1/2`). The shift to `{0, …}` changes nothing (the
   isolation lemma needs no positivity). The paper's per-container draws are superpolynomially
   many in total, so they cannot be on the input. The multiplier is `2nm + 1` with the global
   `m ≤ n(n−1)` instead of `2n m_i + 1` (the degree grows only polynomially). In the planned
   proof the containers are listed for the reweighted digraph `gW G ρ`.
6. "Computed with one-sided error" is read for a deterministic machine on the input extended by
   the random choices: never below the optimum for EVERY choice, equal to it for at least half
   of the choices, time and space bounds for every choice (worst case over `ρ`). The random word
   is two-way and re-readable and its length enters both bounds (harmless: `m(2⌈log₂ 2m⌉+1) =
   poly(n)` bits, storable within the space bound). The random source is exact uniform numbers in
   `{0, …, 2m − 1}`, not fair bits (the paper has the same idealisation, as does `RingCSPSpecParity`).
7. Output `none` for `∞`, `some w` for `w` (`optWord`); weights are natural numbers, so the
   paper's `ℤ` is `ℕ`.
8. The rate is `n log log n/√log n` as in the paper, not the `(log log n)²` rate of `thm:tsp`.
   The bounds are in the length of the input including `ρ`, which is at most
   `(|instance| + 1)²` (deviation 3).

## Falsity checks (worst cases)

* `n = 2`: `IsHam` needs both arcs `(0,1)`, `(1,0)`; the machine can treat small `n` as any `n`.
* Tight case `n = 2`, `m = 2` (both arcs): one Hamiltonian cycle, so the least cycle is isolated
  for every `ρ` and the probability is `1`.
* `out` is determined by the run of `M` on `randWord G ρ` (the machine is deterministic).
* No Hamiltonian cycle: `OneSidedTsp` forces `out ρ = none` for every `ρ`, and then
  `IsOptMin none` holds, so the probability is `1`.
* `m = 0` arcs (`n ≥ 2`): `Fin 0 → Fin 0` has exactly one element, `prob` is `0/1` or `1/1`;
  there is no Hamiltonian cycle, so `out = none` and the probability is `1`.
* `W = 0`: the bound keeps the factor `(n + |input| + 1)^e ≥ 1`; all weights are `0`.
* Small `n`: `τ(n) ≥ 0` and `⌈2^{c₀ τ(n)}⌉ ≥ 1`, so the bound is at least `c (n + |input| + 1)^e`,
  enough for a brute force on any fixed finite set of `n` (the constants are existential).

## Why it is achievable with the existing machinery

The Lean route takes the exact integer coefficient from the `W`-free engine and then its parity
(no `lem:space-w`, no padding), unlike the paper.

The planned machine replaces the arc weights by `(2nm + 1) wt(e) + ρ(e)` (so the least new
weight is attained exactly by the Hamiltonian cycles of least weight and least `ρ`), lists the
containers of `RingCSP.ContSp` (`contFoldSM`, `memHM`, as for `thm:tsp`) and, on each container
plus one arc, finds the least degree with an ODD coefficient of a new CSP for coloured cycle
covers, whose coefficients are computed exactly, one at a time, by the `W`-free engine
`RingCSP.WFree.engPtM` (exact integers over `ℤ/q^K`; the parity is then read off). The CSP has
`O(n log log n)` Boolean variables and scopes of `O(n^{2/3} log n)` variables, so
`RingCSP.Cont.engLam_le` (`cor:large-constraints`) gives `2^{O(n log log n/√log n)}`, and
`RingCSP.WFree.io_bridge_space2` gives the single-tape machine (squaring the step count).
-/
module

public import RingCSP.SpecSpace3

@[expose] public section

namespace RingCSPSpecTspRand

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecSpace2 RingCSPSpecSpace3

/-- The rate `τ(n) = n log₂log₂(n+4)/√log₂(n+4)` (`RingCSPSpecParity.rateLL`). -/
noncomputable def trRate (n : ℕ) : ℝ :=
  (n : ℝ) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4))

/-- The time bound `c · ⌈2^{c₀ τ(n)}⌉ · (n + |input| + W + 1)^e`. -/
noncomputable def trBound (c₀ : ℝ) (c e n W len : ℕ) : ℕ :=
  c * ⌈(2 : ℝ) ^ (c₀ * trRate n)⌉₊ * (n + len + W + 1) ^ e

/-- The input word: the digraph, then the random choices `ρ(0), …, ρ(m−1)`. -/
def randWord (G : Digraph) (ρ : Fin G.arcs.length → Fin (2 * G.arcs.length)) : List Bool :=
  encNats (G.nats ++ List.ofFn fun i => (ρ i : ℕ))

/-- One-sided error: a returned weight `w` is at least the weight of some Hamiltonian cycle
(so never less than the least weight; `none`, i.e. `∞`, is always allowed). -/
def OneSidedTsp (G : Digraph) (o : Option ℕ) : Prop :=
  ∀ w, o = some w → ∃ s, G.IsHam s ∧ G.hamWt s ≤ w

/-- Paper `prop:tsp-randomised`. One machine reads a digraph and random choices
`ρ : Fin m → Fin (2m)` and writes `optWord (out ρ)`; for every `ρ` the output is never less
than the least weight of a Hamiltonian cycle and the run takes time
`c ⌈2^{c₀ τ(n)}⌉ (n + |input| + W + 1)^e` and space `c (n + |input| + 1)^e`; and for at least half
of the `ρ` the output is the least weight (`none` iff there is no Hamiltonian cycle). -/
def PropTspRandomised : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
        ∃ out : (Fin G.arcs.length → Fin (2 * G.arcs.length)) → Option ℕ,
          (∀ ρ, OneSidedTsp G (out ρ) ∧
            OutputsWithinTimeSpace M ((randWord G ρ).map enc) ((optWord (out ρ)).map enc)
              (trBound c₀ c e G.n G.W (randWord G ρ).length)
              (wfSpace c e G.n (randWord G ρ).length)) ∧
          1 / 2 ≤ RingCSPSpecParity.prob (n := G.arcs.length)
            (fun ρ => IsOptMin (out ρ) G.IsHam G.hamWt)

end RingCSPSpecTspRand
