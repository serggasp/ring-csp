/-
Ring CSP paper, Lean specification: `lem:space-w` for every `β` (Galois rings), the "coefficients
one at a time" of `sec:costs`, and the space bounds in `log W` of `prop:space`(`it:space-costs`) and
of `thm:setcover` (statements only, no proofs).

## What the paper says

* `lem:space-w`. For a prime `q` and `ν, β ≥ 1`, let `𝔾 = 𝔾_{q,ν,β} = (ℤ/q^ν)[z]/(f)` with `f`
  monic of degree `β` and irreducible modulo `q` ("found by exhaustive search in time
  `q^{O(β)}`"), `r = q^β − 1`, and `Γ` the nonzero Teichmüller representatives `x^{q^{ν−1}}`, `x`
  running over the `q^β − 1` nonzero polynomials in `z` of degree `< β` with coefficients in
  `{0, …, q − 1}`. For `P ∈ ℤ[t]` of degree `< r` and `e ≤ r − 1`, the coefficient `c` of `t^e`
  satisfies `r c = Σ_{y ∈ Γ} y^{r − e} P(y)` in `𝔾`, `r` is a unit, and the sum determines `c`
  modulo `q^ν`.
* The paragraph after it defines "computing the coefficients one at a time, modulo `2^ν` and
  with the degree bound `D`": `q = 2`; for `s` indeterminates substitute `t^{(D+1)^{i−1}}` for
  `t_i` (the coefficient of `t_1^{e_1} ⋯ t_s^{e_s}` becomes that of `t^e`,
  `e = Σ_i e_i (D+1)^{i−1}`, degree `< (D+1)^s`), take the least `β` with `2^β ≥ (D+1)^s + 1`;
  at most `2 (D+1)^{2s}` partition functions give all coefficients.
* `prop:space`(`it:space-costs`): computing the coefficients one at a time, the algorithms of
  `cor:genfun`(`it:genfun-costs`), `cor:linear-constraints`, `cor:parity-isolation`, the rows
  (G), (K), (S) of `tab:weighted` and every row of `tab:further` but the last meet their time
  bounds in space polynomial in the input size and `log W`; `cor:value` in space polynomial in
  the input size; `cor:genfun`(`it:genfun-poly`) and `cor:costs` in space polynomial in the
  input size, `s` and `W`. Over `𝔾_{q,ν,β}` an element counts `β ν ⌈log q⌉` bits.
* `thm:setcover`: time `2^{O(κ log(1/κ) n)} poly(n, m, W)` and space `poly(n, m, log W)`.
* `app:lean` lists as not in Lean: the bounds in `log W` of `prop:space`(`it:space-costs`), of
  `thm:setcover` and of the last row of `tab:further`, and `lem:space-w` for `β ≥ 2`.

## What is stated here (phase 1)

Mathematics (no model):
* `LemSpaceW`: `lem:space-w` for every prime `q` and all `ν, β ≥ 1`, with `Γ` as a `Finset`
  (`teichSet`, the images of the `q^β − 1` digit polynomials), its cardinality `r`, the unit `r`,
  and the injectivity of `ℤ/q^ν → 𝔾` ("the sum determines `c` modulo `q^ν`").
* `ExistsGaloisModulus`: a monic `f` of degree `β` irreducible modulo `q` exists among the `q^β`
  monic polynomials with coefficients in `{0, …, q − 1}` (what the exhaustive search scans).
* `KronSubst`, `KronOneAtATime`: the substitution `t_i ↦ t^{(D+1)^{i−1}}` and the defined phrase
  (`q = 2`, `β = betaFor s D`, the bounds on `β`, on `r`, the count `r (D+1)^s < 2 (D+1)^{2s}` of
  evaluations for all coefficients, and the coefficient identity in `𝔾_{2,ν,β}` for every
  `ν ≥ 1`).

Register programs at bit costs over `𝔾_{2,ν,β}` (the model of `RingCSPSpecSpace2.CorLinearRateSpace`
and `CorParityIsolationSpace`, with the ring `𝔾_{2,ν,β}` in place of `ℤ/2^{n+1}` and
`𝔽₂[t]/(t^{D+1})`): an element has `gBits ν β = ν β` bits; a multiplication costs
`(νβ + 1)^2`, any other instruction or query `νβ + 1`; space is `(νβ + 1) · rNumRegs`. The
programs read the data through the same queries as the time statements (coefficient, polarity or
power-of-`t` queries) and, in addition, the Teichmüller point number `p` (`teichPt`); a value of
a constraint at a point is built by the program from these queries. In every statement the time
and space conjuncts stand outside the quantifiers over the modulus `f` (and over the data read
through queries: `a`, `cost`, `w`, `𝓕`), so only correctness depends on them.
* `CorLinearRateLogW` (`cor:linear-constraints`(`it:linear-rate`)), `CorLinearSparseLogW`
  (`cor:linear-constraints`(`it:linear-sparse`)): one program for each target `v`; register `0`
  ends with the image of `u ∈ ℤ/2^{n+1}` with `u.val = N_v` (so `N_v < 2^{n+1}` and the
  register determines `N_v`); the SUM of the costs over all `(nW+1)^s` targets is at most
  `linBound` (resp. the bound of `RingCSPSpecCosts.CorLinearSparseBit`); the space of every program is
  at most `c (n + s log₂(nW + 2) + 2)^c` bits (`logSpace`).
* `CorParityIsolationLogW` (`cor:parity-isolation`), `CorConnectedLogW` (the connected row of
  `tab:further`, `RingCSPSpecParity.CorConnected`): lists of runs over `𝔾_{2,1,β} = 𝔽_{2^β}`, each run
  tests one coefficient; the output is the least label of a run with a nonzero result; total time
  `tBound` as in `RingCSPSpecParity`, space (largest run) `c (n+1)^c (log₂(W+2))^c` bits. Only
  nonzero-ness of a coefficient modulo `2` is used, so no exactness clause is needed.
* `CorGenfunCostsLogW` (`cor:genfun`(`it:genfun-costs`), the counts): for every reduced shape,
  every `W ≥ 1` and every cost bound `a ≤ m W`, a program whose register `0` ends with the image
  of `u ∈ ℤ/2^ν` with `u.val = N_a`, the number of feasible assignments of cost `a`, over
  `𝔾_{2,ν,β}` with `ν = costNu S`, `β = betaFor 1 (m W)`; the SUM of the costs over the `mW + 1`
  values of `a` is at most `2^{c L/√log₂(2 + L/B)} (L + W + 2)^c`, the space of every program at
  most `c (L + 1)^c (log₂(W+2))^c` bits.

Single-tape Turing machines (`RingCSPSpecSpace2.OutputsWithinTimeSpace`, every cell counted):
* `ThmSetCoverSpaceLogW` (`thm:setcover`): `RingCSPSpecSpace2.ThmSetCoverSpace` verbatim (same
  hypotheses, same time bound `scBound`, `W` in binary in the input as in `RingCSPSpecCont`) with the
  space `c (n + |input| + 1)^e` in place of `c (n + W + |input| + 1)^e`. `ImpliesSetCoverLogW`
  (a proof target) says that it implies `ThmSetCoverSpace`.

## Models and deviations

1. Register statements (all of `it:space-costs` stated here except `thm:setcover`) keep the
   register model of `RingCSPSpecSpace2` (its deviations 3–4 and the "formula-size" caveat). `RInstr`
   has no constant instruction (only `zero`, `one`, `neg`, `add`, `mul`, `query`): integer
   constants such as `r^{-1} mod 2^ν` are built by instructions and paid for. What is free is the
   unrolled program text, the loops over points and targets, and the query indices. The
   Teichmüller point `teichPt` and the oracle answers `y^{w(v)}`, `y^{ω(v)}` (parity runs) and
   `y^{cost}` (genfun costs) are oracle answers, at cost `νβ + 1` each; the paper computes these
   with `ν − 1` squarings (the point) and `O(log W)` multiplications (the powers), which the
   register model does not charge. The program `A` may depend non-uniformly on the instance
   (`n, s, W`, the formula or shape) and on the target, but not on `f` nor on the data read
   through queries. The content is that the time bounds hold, with every recomputation counted,
   by programs over a ring whose elements have `poly(n, s, log W)` bits and with `poly(n)`
   registers. The machine form of these claims (`W` in binary on the tape) is phase 2/3 of the
   plan; no Turing machine for `thm:weighted-rate` exists in this development. No bridge from
   these register statements to the earlier ones (`RingCSPSpecSpace2`, `RingCSPSpecSpace4`) is possible or
   stated: the rings differ (`𝔾_{2,ν,β}` versus `ℤ/2^{n+1}[t]` truncated or `𝔽₂[t]/(t^{D+1})`).
2. The modulus `f` is universally quantified: each program must work over `𝔾_{2,ν,β}` for EVERY
   admissible `f` (`IsGaloisModulus 2 β f`). The register statements are non-vacuous only
   together with `ExistsGaloisModulus` at `(2, betaFor s (n W))`, `(2, parBeta n W)` and
   `(2, costBeta S W)` (all `≥ 1` by `betaFor`). The search for `f` (time `q^{O(β)}`) is not
   charged in the register model; the paper charges it. Point queries `p ≥ r` repeat points
   (`teichPt` reads only the base-`2` digits of `p + 1` below `β`, so it repeats a point or is
   `0`); the programs only need `p < r`, and such queries are harmless.
3. One program per target (`v`, `a`) or one run per coefficient: the paper computes all
   coefficients one after another in one algorithm; its space is the largest space of a program
   (stated for every target), its time the SUM of the costs, which is what the time conjuncts
   bound (for the parity and connected runs, `GAlg.cost` is already the sum). The sum over the
   `(nW+1)^s` (resp. `mW + 1`) targets is absorbed in the stated form of the bound by enlarging
   `c` (`(nW+1)^s ≤ (nW+2)^s`; `mW + 1 ≤ (L + W + 2)^2` since `m ≤ L` for reduced shapes; the
   exponential factors grow with `c`). `GAlg.cost` has no read-off charge (unlike
   `RPProg.cost`, which adds `D + 1` per run): reading off whether register `0` is zero costs
   `νβ` bit tests per run, dominated by the cost of any run with at least one instruction.
4. `ν`: `n + 1` for `cor:linear-constraints` (`N_v ≤ 2^n`), `1` for `cor:parity-isolation` and the
   connected problems (the paper: `ν = 1`), `costNu S = size(Π dom)` for `cor:genfun`. Register
   `0` holds the image of `N_v`, `N_a` (the program builds `r^{-1} mod 2^ν` by the binary method
   and multiplies by it); the exactness clause `∃ u : ℤ/2^ν, algebraMap u = rrun … 0 ∧
   u.val = N` says that the count is `< 2^ν` and, with the injectivity of `ℤ/2^ν → 𝔾`
   (`LemSpaceW`), that the register determines it.
5. Space bounds are in terms of `n`, `s`, `log₂(nW + 2)` (`logSpace`), of `n` and `log₂(W + 2)`
   (`parSpace`, no `s`), resp. of `L` and `log₂(W + 2)`, not of "the input size": in the register
   model the input is queried, not stored. `log₂(nW + 2)` is at most the bit length of the input
   when `W` is written in binary.
6. `thm:setcover`: space `c (n + |input| + 1)^e`, with `n` kept since it is written in binary and
   may exceed the input length (as `RingCSPSpecSpace3`); `|input| ≥ m`, `|input| ≥ log₂ W`. The list
   of a set in `SCInst` may repeat an element (`setOf` takes its `toFinset`), so `|input|` is
   `poly(n, m, log W)` only for duplicate-free lists (for those every list has length `≤ n`);
   this is inherited from `ThmSetCoverSpace`.
   The paper computes each count of the oracle from `poly(m, W)` values in a ring with
   `O(m log(mW))`-bit elements (`q = 2`, `β ≥ 2`); the planned Lean proof uses `β = 1` (`ℤ/q^K`,
   `q` the least prime `≥ m W + 2`), whose elements also have `O(m log(mW))` bits, and the
   machinery of `RingCSP.WFree`.
7. Not stated here (later phases): `cor:value` with space polynomial in
   the input size, the least and the largest cost of `cor:genfun`(`it:genfun-costs`) (only the
   counts `N_a` are stated; the least/largest cost, as a machine statement with `W` in binary, is
   kept for a later phase), the rows (G), (K), (S) of `tab:weighted` and the rows of
   `tab:further` other than the connected one (they have no Lean time statements yet). Not
   stated at all: the last row of `tab:further` (it rests on the reduction of
   [Zamir](https://hexagonmath.org/2612.00667v1) from list edge colouring to `k`-Set Cover with
   a family of hash functions, which is not formalised and has no Lean time statement).
   `cor:genfun`(`it:genfun-poly`) and `cor:costs` (space polynomial in `W`) are already stated in
   `RingCSPSpecSpace4`.
-/
module

public import RingCSP.SpecSpace2
public import RingCSP.SpecSpace4

@[expose] public section

namespace RingCSPSpecSpaceLogW

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecSpace RingCSPSpecSpace2

/-! ## Galois rings and Teichmüller representatives -/

/-- The Galois ring `𝔾 = (ℤ/q^ν)[z]/(f)`. -/
abbrev GalRing (q ν : ℕ) (f : Polynomial ℤ) : Type :=
  AdjoinRoot (f.map (Int.castRingHom (ZMod (q ^ ν))))

/-- `f` is monic of degree `β` and irreducible modulo `q`. -/
def IsGaloisModulus (q β : ℕ) (f : Polynomial ℤ) : Prop :=
  f.Monic ∧ f.natDegree = β ∧ Irreducible (f.map (Int.castRingHom (ZMod q)))

/-- The digit polynomial `Σ_{i<β} d_i z^i` of `j`, with the base-`q` digits `d_i` of `j`. -/
noncomputable def digitElt (q ν β : ℕ) (f : Polynomial ℤ) (j : ℕ) : GalRing q ν f :=
  ∑ i ∈ Finset.range β, ((j / q ^ i % q : ℕ) : GalRing q ν f) * AdjoinRoot.root _ ^ i

/-- The Teichmüller point number `j` (`j < q^β − 1`): `x^{q^{ν−1}}` for the digit polynomial `x`
of `j + 1`. -/
noncomputable def teichPt (q ν β : ℕ) (f : Polynomial ℤ) (j : ℕ) : GalRing q ν f :=
  digitElt q ν β f (j + 1) ^ q ^ (ν - 1)

/-- `Γ`: the nonzero Teichmüller representatives. -/
noncomputable def teichSet (q ν β : ℕ) (f : Polynomial ℤ) : Finset (GalRing q ν f) := by
  classical
  exact (Finset.range (q ^ β - 1)).image (teichPt q ν β f)

/-- Paper `lem:space-w`, for every prime `q` and all `ν, β ≥ 1`: with `r = q^β − 1`, `r` is a unit
of `𝔾`, `ℤ/q^ν → 𝔾` is injective, `|Γ| = r`, and `r · [t^e] P = Σ_{y ∈ Γ} y^{r−e} P(y)` for every
`P ∈ ℤ[t]` of degree `< r` and every `e < r`. -/
def LemSpaceW : Prop :=
  ∀ q ν β : ℕ, q.Prime → 1 ≤ ν → 1 ≤ β → ∀ f : Polynomial ℤ, IsGaloisModulus q β f →
    IsUnit ((q ^ β - 1 : ℕ) : GalRing q ν f) ∧
    Function.Injective (algebraMap (ZMod (q ^ ν)) (GalRing q ν f)) ∧
    (teichSet q ν β f).card = q ^ β - 1 ∧
    ∀ P : Polynomial ℤ, P.natDegree < q ^ β - 1 → ∀ e : ℕ, e < q ^ β - 1 →
      ((q ^ β - 1 : ℕ) : GalRing q ν f) * (P.coeff e : GalRing q ν f) =
        ∑ y ∈ teichSet q ν β f, y ^ (q ^ β - 1 - e) * Polynomial.aeval y P

/-- The modulus `f` of `lem:space-w` exists, among the monic polynomials of degree `β` with
coefficients in `{0, …, q − 1}` (the candidates of the paper's exhaustive search). -/
def ExistsGaloisModulus : Prop :=
  ∀ q β : ℕ, q.Prime → 1 ≤ β →
    ∃ f : Polynomial ℤ, IsGaloisModulus q β f ∧ ∀ i, 0 ≤ f.coeff i ∧ f.coeff i < q

/-! ## Computing the coefficients one at a time -/

/-- The Kronecker substitution `t_i ↦ t^{(D+1)^{i−1}}` (`t_1` is `Fin` index `0`). -/
noncomputable def kronPoly (s D : ℕ) (P : MvPolynomial (Fin s) ℤ) : Polynomial ℤ :=
  MvPolynomial.aeval (fun i : Fin s => (Polynomial.X : Polynomial ℤ) ^ ((D + 1) ^ (i : ℕ))) P

/-- The exponent `Σ_i e_i (D+1)^{i−1}` of `t_1^{e_1} ⋯ t_s^{e_s}` after the substitution (the
index of `RingCSPSpecCosts.boxVec`). -/
def kronIdx (s D : ℕ) (e : Fin s → ℕ) : ℕ := ∑ i, e i * (D + 1) ^ (i : ℕ)

/-- The least `β` with `2^β ≥ (D+1)^s + 1`. -/
def betaFor (s D : ℕ) : ℕ := Nat.clog 2 ((D + 1) ^ s + 1)

/-- The substitution: degree `< (D+1)^s`, and the coefficient of `t^{kronIdx e}` is that of
`t^e`, for polynomials of degree at most `D` in each indeterminate. -/
def KronSubst : Prop :=
  ∀ (s D : ℕ) (P : MvPolynomial (Fin s) ℤ), (∀ i, P.degreeOf i ≤ D) →
    (kronPoly s D P).natDegree < (D + 1) ^ s ∧
    ∀ e : Fin s → ℕ, (∀ i, e i ≤ D) →
      kronIdx s D e < (D + 1) ^ s ∧
      (kronPoly s D P).coeff (kronIdx s D e) = P.coeff (Finsupp.equivFunOnFinite.symm e)

/-- "Computing the coefficients one at a time, modulo `2^ν` and with the degree bound `D`":
with `β = betaFor s D` and `r = 2^β − 1`: `β ≥ 1`, `(D+1)^s ≤ r < 2 (D+1)^s`, the `(D+1)^s`
coefficients need `r (D+1)^s < 2 (D+1)^{2s}` evaluations (the paper's count), `β ≤ s ⌈log₂(D+2)⌉ +
1`, and in
`𝔾_{2,ν,β}`, for every admissible `f`, `r · [t^e] P = Σ_{y ∈ Γ} y^{r − kronIdx e} P(y, y^{D+1}, …)`. -/
def KronOneAtATime : Prop :=
  ∀ s D : ℕ,
    1 ≤ betaFor s D ∧ (D + 1) ^ s ≤ 2 ^ betaFor s D - 1 ∧
    2 ^ betaFor s D - 1 < 2 * (D + 1) ^ s ∧
    (2 ^ betaFor s D - 1) * (D + 1) ^ s < 2 * (D + 1) ^ (2 * s) ∧
    betaFor s D ≤ s * Nat.clog 2 (D + 2) + 1 ∧
    ∀ ν : ℕ, 1 ≤ ν → ∀ f : Polynomial ℤ, IsGaloisModulus 2 (betaFor s D) f →
      ∀ P : MvPolynomial (Fin s) ℤ, (∀ i, P.degreeOf i ≤ D) →
      ∀ e : Fin s → ℕ, (∀ i, e i ≤ D) →
        ((2 ^ betaFor s D - 1 : ℕ) : GalRing 2 ν f) *
            (P.coeff (Finsupp.equivFunOnFinite.symm e) : GalRing 2 ν f) =
          ∑ y ∈ teichSet 2 ν (betaFor s D) f, y ^ (2 ^ betaFor s D - 1 - kronIdx s D e) *
            MvPolynomial.aeval (fun i : Fin s => y ^ ((D + 1) ^ (i : ℕ))) P

/-! ## Register programs over `𝔾_{2,ν,β}`: common definitions -/

/-- The bit length `ν β` of an element of `𝔾_{2,ν,β}`. -/
def gBits (ν β : ℕ) : ℕ := ν * β

/-- The bit cost of a register program over `𝔾_{2,ν,β}`: `(νβ + 1)^2` per multiplication,
`νβ + 1` per other instruction or query. -/
def gCost {Q : Type} (ν β : ℕ) (P : List (RInstr Q)) : ℕ :=
  rBitCost ((gBits ν β + 1) ^ 2) (gBits ν β + 1) P

/-- The bit space of a register program over `𝔾_{2,ν,β}`: `νβ + 1` bits per register. -/
def gSpace {Q : Type} (ν β : ℕ) (P : List (RInstr Q)) : ℕ := (gBits ν β + 1) * rNumRegs P

/-- The space bound `c (n + s log₂(nW + 2) + 2)^c` bits. -/
noncomputable def logSpace (c : ℝ) (n s W : ℕ) : ℝ :=
  c * ((n : ℝ) + s * Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c

/-! ## `cor:linear-constraints`(`it:linear-rate`) -/

section LinRate

open RingCSPSpecWRate

/-- Queries: the coefficient queries of `linOracle`, and the Teichmüller point `p`. -/
abbrev LinQG (n s W : ℕ) : Type := LinQuery n s W ⊕ ℕ

/-- The oracle over `𝔾_{2,ν,β}`. -/
noncomputable def linOracleG {n s W : ℕ} (a : Fin s → Fin n → Fin (W + 1)) (ν β : ℕ)
    (f : Polynomial ℤ) : LinQG n s W → GalRing 2 ν f
  | .inl q => if ∀ j, (q.2 j : ℕ) = a j q.1 then 1 else 0
  | .inr p => teichPt 2 ν β f p

/-- `cor:linear-constraints`(`it:linear-rate`) in space polynomial in `n`, `s` and `log W`: for
every `k ≥ 2` there are `c > 0` and register programs, one for each `n, s, W`, formula `F` and
target `v`, over `𝔾_{2,n+1,β}` with `β = betaFor s (nW)` (for every admissible modulus `f`), that
end with the image of `u ∈ ℤ/2^{n+1}`, `u.val = N_v`, in register `0`; the sum of the bit costs
over all targets is at most `linBound c n s W` and every program has at most
`c (n + s log₂(nW+2) + 2)^c` bits of registers. -/
def CorLinearRateLogW : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∃ A : (n s W : ℕ) → Clauses n → Exps s (n * W) → List (RInstr (LinQG n s W)),
    ∀ (n s W : ℕ) (F : Clauses n), 1 ≤ s → 1 ≤ W → (∀ cl ∈ F, cl.length ≤ k) →
      (∀ (a : Fin s → Fin n → Fin (W + 1)) (f : Polynomial ℤ),
        IsGaloisModulus 2 (betaFor s (n * W)) f → ∀ v : Exps s (n * W),
        ∃ u : ZMod (2 ^ (n + 1)),
          algebraMap (ZMod (2 ^ (n + 1))) (GalRing 2 (n + 1) f) u =
            rrun (linOracleG a (n + 1) (betaFor s (n * W)) f) (A n s W F v) 0 ∧
          u.val = numV F a v) ∧
      (∑ v : Exps s (n * W), ((gCost (n + 1) (betaFor s (n * W)) (A n s W F v) : ℕ) : ℝ)) ≤
        linBound c n s W ∧
      ∀ v : Exps s (n * W),
        ((gSpace (n + 1) (betaFor s (n * W)) (A n s W F v) : ℕ) : ℝ) ≤ logSpace c n s W

end LinRate

/-! ## `cor:linear-constraints`(`it:linear-sparse`) -/

section LinSparse

open RingCSPSpecCosts

/-- Queries: the polarity and column queries of `lOracle`, and the Teichmüller point `p`. -/
abbrev LQG (n s : ℕ) : Type := LQ n s ⊕ ℕ

/-- The oracle over `𝔾_{2,ν,β}`. -/
noncomputable def lOracleG (ν β : ℕ) (f : Polynomial ℤ) (n s : ℕ) (F : List (List (ℕ × Bool)))
    (a : Fin s → Fin n → ℕ) : LQG n s → GalRing 2 ν f
  | .inl q => lOracle (GalRing 2 ν f) n s F a q
  | .inr p => teichPt 2 ν β f p

/-- `cor:linear-constraints`(`it:linear-sparse`) in space polynomial in `n`, `s` and `log W`: as
`RingCSPSpecCosts.CorLinearSparseBit` (same hypotheses, same time bound), with one register program
for each target `v` over `𝔾_{2,n+1,β}`, `β = betaFor s (nW)`, register `0` ending with the image
of `u ∈ ℤ/2^{n+1}`, `u.val = N_v`; the sum of the bit costs over all targets
`v ∈ {0, …, nW}^s` is within the time bound, and every program has at most
`c (n + s log₂(nW+2) + 2)^c` bits of registers. -/
def CorLinearSparseLogW : Prop :=
  ∀ c₀ : ℕ, 1 ≤ c₀ → ∃ c : ℝ, 0 < c ∧
    ∃ A : (n s W : ℕ) → List (List ℕ) → (Fin s → ℕ) → List (RInstr (LQG n s)),
    ∀ n s W : ℕ, 1 ≤ s → 1 ≤ W →
      ∀ F : List (List (ℕ × Bool)),
        (∀ cl ∈ F, ∀ l ∈ cl, l.1 < n) → (∀ cl ∈ F, (cl.map Prod.fst).Nodup) →
        (F.map List.length).sum ≤ c₀ * n →
        (∀ (a : Fin s → Fin n → ℕ), (∀ j i, a j i ≤ W) →
          ∀ f : Polynomial ℤ, IsGaloisModulus 2 (betaFor s (n * W)) f →
          ∀ v : Fin s → ℕ, (∀ j, v j ≤ n * W) →
          ∃ u : ZMod (2 ^ (n + 1)),
            algebraMap (ZMod (2 ^ (n + 1))) (GalRing 2 (n + 1) f) u =
              rrun (lOracleG (n + 1) (betaFor s (n * W)) f n s F a) (A n s W (occ F) v) 0 ∧
            u.val = RingCSPSpecCosts.numV n s F a v) ∧
        (∑ v ∈ Fintype.piFinset fun _ : Fin s => Finset.range (n * W + 1),
            ((gCost (n + 1) (betaFor s (n * W)) (A n s W (occ F) v) : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (c * n / Real.sqrt (Real.logb 2 (2 + n))) * ((n * W + 2 : ℕ) : ℝ) ^ (c * s) ∧
        ∀ v : Fin s → ℕ, (∀ j, v j ≤ n * W) →
          ((gSpace (n + 1) (betaFor s (n * W)) (A n s W (occ F) v) : ℕ) : ℝ) ≤ logSpace c n s W

end LinSparse

/-! ## `cor:parity-isolation` and the connected problems -/

section Par

open RingCSPSpecParity

/-- The degree parameter `β` of the parity runs: `betaFor 1 ((2n²+1)(nW+1))`. -/
def parBeta (n W : ℕ) : ℕ := betaFor 1 ((2 * n ^ 2 + 1) * (n * W + 1))

/-- Queries of a run: a query of `DQ` (`t`, `t^{w(v)}`, `t^{ω(v)}`) at the Teichmüller point `p`. -/
abbrev DQG (n : ℕ) : Type := DQ n × ℕ

/-- The oracle over `𝔽_{2^β} = 𝔾_{2,1,β}`: `t` is replaced by the point `p`. -/
noncomputable def dOracleG {n : ℕ} (β : ℕ) (f : Polynomial ℤ) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n)) : DQG n → GalRing 2 1 f
  | (.t, p) => teichPt 2 1 β f p
  | (.tw v, p) => teichPt 2 1 β f p ^ w v
  | (.tr v, p) => teichPt 2 1 β f p ^ (ω v : ℕ)

/-- A run: a label `a` and a register program. -/
structure GRun (n : ℕ) where
  a : ℕ
  prog : List (RInstr (DQG n))

/-- The result of a run: its label if register `0` ends nonzero, `⊤` otherwise. -/
noncomputable def GRun.result {n : ℕ} (β : ℕ) (f : Polynomial ℤ) (p : GRun n) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n)) : WithTop ℕ := by
  classical
  exact if rrun (dOracleG β f w ω) p.prog 0 = 0 then ⊤ else (p.a : WithTop ℕ)

/-- An algorithm's answer for one input: a list of runs. -/
abbrev GAlg (n : ℕ) : Type := List (GRun n)

/-- The output: the least result of the runs (`⊤` for none). -/
noncomputable def GAlg.output {n : ℕ} (β : ℕ) (f : Polynomial ℤ) (A : GAlg n) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n)) : WithTop ℕ :=
  (A.map fun p => p.result β f w ω).foldr min ⊤

/-- The total bit cost of the runs over `𝔽_{2^β}`. -/
def GAlg.cost {n : ℕ} (β : ℕ) (A : GAlg n) : ℕ := (A.map fun p => gCost 1 β p.prog).sum

/-- The bit space: the largest space of a run (runs are executed one at a time; the running
minimum is one label). -/
def GAlg.space {n : ℕ} (β : ℕ) (A : GAlg n) : ℕ := (A.map fun p => gSpace 1 β p.prog).foldr max 0

/-- The space bound `c (n+1)^c (log₂(W+2))^c` bits. -/
noncomputable def parSpace (c : ℝ) (n W : ℕ) : ℝ :=
  c * ((n : ℝ) + 1) ^ c * (Real.logb 2 ((W : ℝ) + 2)) ^ c

/-- `cor:parity-isolation` in space polynomial in `n` and `log W`: `RingCSPSpecParity.CorParityIsolation`
(same hypotheses, same time bounds `tBound`, the same `c` for time and space) for runs over
`𝔽_{2^β}`, `β = parBeta n W`, for every admissible modulus `f`, with at most
`c (n+1)^c (log₂(W+2))^c` bits of space. Costs are static: the time and space conjuncts stand
outside the quantifiers over `𝓕`, `w` and `f`. -/
def CorParityIsolationLogW : Prop :=
  ∀ k b : ℕ, 2 ≤ k → 1 ≤ b →
    ∃ c : ℝ, 0 < c ∧ ∃ A : (n W : ℕ) → RingCSPSpecParity.PInst n → GAlg n,
      (∀ (n W : ℕ) (I : RingCSPSpecParity.PInst n), I.IsKCNF k → I.N ≤ b * n →
        (∀ (𝓕 : Finset (Finset (Fin n))) (w : Fin n → ℕ), (∀ v, w v ≤ W) →
          (∀ X, Odd (I.extCount X) ↔ X ∈ 𝓕) →
          ∀ f : Polynomial ℤ, IsGaloisModulus 2 (parBeta n W) f →
          (∀ ω, wStar 𝓕 w ≤ (A n W I).output (parBeta n W) f w ω) ∧
          1 / 2 ≤ prob (fun ω => (A n W I).output (parBeta n W) f w ω = wStar 𝓕 w)) ∧
        (((A n W I).cost (parBeta n W) : ℕ) : ℝ) ≤ tBound c (rateLL n) W ∧
        (((A n W I).space (parBeta n W) : ℕ) : ℝ) ≤ parSpace c n W) ∧
      ∀ b' : ℕ, ∃ c' : ℝ, 0 < c' ∧
        ∀ (n W : ℕ) (I : RingCSPSpecParity.PInst n),
          I.IsKCNF k → I.N ≤ b * n → I.F.length ≤ b' * n →
          (((A n W I).cost (parBeta n W) : ℕ) : ℝ) ≤ tBound c' (rateS n) W

/-- The connected row of `tab:further` (`RingCSPSpecParity.CorConnected`) in space polynomial in `n`
and `log W`: as `CorConnected`, for runs over `𝔽_{2^β}`, `β = parBeta n W`, every admissible `f`,
with at most `c (n+1)^c (log₂(W+2))^c` bits of space, the same `c` as the time bound; time and
space outside the quantifiers over `w` and `f`. -/
def CorConnectedLogW : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : (n W : ℕ) → SimpleGraph (Fin n) → ConnProb n → GAlg n,
    (∀ (n W : ℕ) (G : SimpleGraph (Fin n)) (p : ConnProb n),
      (∀ w : Fin n → ℕ, (∀ v, w v ≤ W) →
        ∀ f : Polynomial ℤ, IsGaloisModulus 2 (parBeta n W) f →
        (∀ ω, optW G p w ≤ (A n W G p).output (parBeta n W) f w ω) ∧
        1 / 2 ≤ prob (fun ω => (A n W G p).output (parBeta n W) f w ω = optW G p w)) ∧
      (((A n W G p).cost (parBeta n W) : ℕ) : ℝ) ≤ tBound c (rateLL n) W ∧
      (((A n W G p).space (parBeta n W) : ℕ) : ℝ) ≤ parSpace c n W) ∧
    ∀ a : ℕ, ∃ c' : ℝ, 0 < c' ∧
      ∀ (n W : ℕ) (G : SimpleGraph (Fin n)) (p : ConnProb n),
        G.edgeSet.ncard ≤ a * n →
        (((A n W G p).cost (parBeta n W) : ℕ) : ℝ) ≤ tBound c' (rateS n) W

end Par

/-! ## `cor:genfun`(`it:genfun-costs`), counts -/

/-- Cost functions of a shape: `none` is the cost `∞` (infeasible). -/
abbrev Costs (S : Shape) : Type := (j : Fin S.m) → S.Assign (S.scope j) → Option ℕ

/-- `N_a`: the number of feasible assignments of cost `a`. -/
noncomputable def costCount (S : Shape) (cost : Costs S) (a : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun φ : S.FullAssign =>
    (∀ j, cost j (fun x => φ x) ≠ none) ∧ ∑ j, (cost j (fun x => φ x)).getD 0 = a).card

/-- `ν = size(Π dom)`, so that every count is `< 2^ν`. -/
def costNu (S : Shape) : ℕ := Nat.size (Fintype.card S.FullAssign)

/-- `β = betaFor 1 (m W)`. -/
def costBeta (S : Shape) (W : ℕ) : ℕ := betaFor 1 (S.m * W)

/-- Queries: a constraint value query `(j, y)` at the Teichmüller point `p` (`some`), or the
point `p` itself (`none`). -/
abbrev CQG (S : Shape) : Type := Option (SQuery S) × ℕ

/-- The oracle over `𝔾_{2,ν,β}`: `y_p^{cost}` for a finite cost, `0` for `∞`; `y_p` for `none`. -/
noncomputable def costOracleG (S : Shape) (cost : Costs S) (ν β : ℕ) (f : Polynomial ℤ) :
    CQG S → GalRing 2 ν f
  | (none, p) => teichPt 2 ν β f p
  | (some q, p) => match cost q.1 q.2 with
    | none => 0
    | some b => teichPt 2 ν β f p ^ b

/-- `cor:genfun`(`it:genfun-costs`) (the counts `N_a`) in space polynomial in `L` and `log W`: for
every reduced shape, `W ≥ 1`, costs in `{0, …, W} ∪ {∞}` and `a ≤ m W`, a register program over
`𝔾_{2,ν,β}` (`ν = costNu S`, `β = betaFor 1 (mW)`, every admissible `f`) ending with the image of
`u ∈ ℤ/2^ν`, `u.val = N_a`, in register `0`; the sum of the bit costs over all `a ≤ m W` is at
most `2^{c L/√log₂(2 + L/B)} (L + W + 2)^c` and every program has at most
`c (L+1)^c (log₂(W+2))^c` bits of registers. -/
def CorGenfunCostsLogW : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : (S : Shape) → (W a : ℕ) → List (RInstr (CQG S)),
    ∀ S : Shape, S.Reduced → ∀ W : ℕ, 1 ≤ W →
      (∀ cost : Costs S, (∀ j y b, cost j y = some b → b ≤ W) →
        ∀ f : Polynomial ℤ, IsGaloisModulus 2 (costBeta S W) f →
        ∀ a : ℕ, a ≤ S.m * W →
        ∃ u : ZMod (2 ^ costNu S),
          algebraMap (ZMod (2 ^ costNu S)) (GalRing 2 (costNu S) f) u =
            rrun (costOracleG S cost (costNu S) (costBeta S W) f) (A S W a) 0 ∧
          u.val = costCount S cost a) ∧
      (∑ a ∈ Finset.range (S.m * W + 1),
          ((gCost (costNu S) (costBeta S W) (A S W a) : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) *
          (S.totalWidth + W + 2) ^ c ∧
      ∀ a : ℕ, a ≤ S.m * W →
        ((gSpace (costNu S) (costBeta S W) (A S W a) : ℕ) : ℝ) ≤
          c * (S.totalWidth + 1) ^ c * (Real.logb 2 ((W : ℝ) + 2)) ^ c

/-! ## `thm:setcover` (single-tape) -/

section SetCover

open RingCSPSpecCont

/-- `thm:setcover`, time AND space `poly(n, m, log W)`: `RingCSPSpecSpace2.ThmSetCoverSpace` with the
space `c (n + |input| + 1)^e` (deviation 6). -/
def ThmSetCoverSpaceLogW : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ (I : SCInst) (k : ℕ), I.WellFormed → 2 ≤ I.n → 1 ≤ k →
        (k : ℝ) / Real.sqrt (Real.logb 2 I.n) ≤ 1 / 3 →
        (∀ i < I.m, (I.setOf i).card ≤ k) →
        ∃ o : Option ℕ, IsOptMin o I.IsCover I.weight ∧
          OutputsWithinTimeSpace M ((encNats I.nats).map enc) ((optWord o).map enc)
            (scBound c₀ c e k I) (c * (I.n + (encNats I.nats).length + 1) ^ e)

/-- The `log W` statement implies the statement of `RingCSPSpecSpace2` (proof target). -/
def ImpliesSetCoverLogW : Prop := ThmSetCoverSpaceLogW → ThmSetCoverSpace

end SetCover

end RingCSPSpecSpaceLogW
