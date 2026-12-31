/-
Paper II (`../paper/main.tex`; `sec:wide` and the statements `enc:reduction-fixed`,
`enc:reduction` of Appendix A as typeset by `\encstatements`; text checked against the working tree
of 2026-12-29, statements unchanged since): draft statements of batch 5.

Statements only (`def … : Prop`) and the constructions they mention; no proofs. Tiers as in
`../../DESIGN.md` §2.4 and `Batch1.lean`: **M** mathematics, **R** reduction correctness (the paper's
construction defined explicitly), **T** running time against an abstract `TimeModel` (stated and
frozen, not provable until a machine model instantiates `TimeModel`).

Environments of batch 5 and their statements.

| Label | Statements | Tier | Hypotheses of the T statement |
|---|---|---|---|
| enc:reduction-fixed | `Enc.FixedSpec` (interface predicate), `Enc.EncReductionFixedT` | –, T | none |
| enc:reduction | `Enc.GenSpec` (interface predicate), `Enc.EncReductionT` | –, T | none |
| thm:tandon-width | `TWNormalFormR`, `TWZeroOneR`, `TWScaleR`, `TWBlocksR`, `TWCountFixedR`, `TWCountGenR`, `TWIntegerBoundR`, `TWPrimesM`, `TWBlockCountM`, `TWParamsM`, `ThmTandonWidthFull` | R, R, R, R, R (given `FixedSpec`), R (given `GenSpec`), R, M, M, M, T | none (named proposition) |
| links | `ThmTandonWidthFullImpliesT` (provable now), `ThmTandonWidthFromAppendixA`, `TandonViaWidthR`, `TandonFromAppendixA` | link, T, R, T | `LemNetworkTime`, `EncReduction(Fixed)T`, `LemTruncation` |
| cor:components-width | `CorComponentsWidthR`, `CorComponentsWidth` | R, T | `ThmTandonWidthT` |
| cor:directed-width | `CorDirectedWidthR`, `CorDirectedWidth` | R, T | `ThmTandonWidthT` |
| lem:vertex-encoding (iii) | `LemVertexEncodingIIIR`, `LemVertexEncodingIIIFull`, `LemVertexEncodingIIIFullImpliesT`, `LemVertexEncodingIIIFromWidth` | R, T, link (T), T | named proposition; from `ThmTandonWidthT`, `CorComponentsWidth`, `LemSizeCostGammaTime` |

The rows 39 to 41 of DESIGN.md (`cor:directed-multiway-cuts`, `cor:modes`, `thm:arc-sets`), tagged
batch 5 in the plan, are not in this file.

How the pieces fit. `Enc.FixedSpec`/`Enc.GenSpec` are the R content of the two reductions for a
*given* reduction (decoder and output map); batches 6 to 8 define Appendix A's reductions and prove
these predicates for them (no existential R form here, DESIGN.md §2.4). The R statements of
thm:tandon-width follow its proof step by step; `TWCountFixedR`/`TWCountGenR` take the predicates as
hypotheses on a given reduction, so that together with `TWNormalFormR`, `TWZeroOneR`, `TWScaleR`, `TWBlocksR`, `TWIntegerBoundR`,
`TWPrimesM` it gives `q_𝓘 Z(𝓘)` from the outputs of the reductions, and `TWBlockCountM`,
`TWParamsM` give the exponent arithmetic of the running time. `ThmTandonWidthFull` (T) implies the
approved hypothesis `ThmTandonWidthT` (`ThmTandonWidthFullImpliesT`, a projection);
`ThmTandonWidthFromAppendixA M` and `TandonFromAppendixA M` (functions of the model, to be proved
for a concrete machine model) state that the reductions,
lem:network (and lem:truncation) give thm:tandon-width and `TandonHyp`.

Deviations common to all statements of this file (each docstring lists its own).
1. Space bounds are out of scope (DESIGN.md §2.6), including `(F3)`/`(R3)` space.
2. `O(·)`, `poly(·)` as constants chosen after the fixed parameters (`B`, `C`, `ε`) and the exponents
   of the hypotheses (`c`, `K'`), with `+1` where small inputs need it (DESIGN.md §2.2); `o(1)` as
   "for every `ε > 0` and `N ≥ N0(ε)`".
3. Lists stand for sets (constraints, clauses, classes, pairs); repetitions are harmless except
   where a statement says otherwise.
4. Finite inputs (DESIGN.md §2.3): inputs of the T statements are words with a computable skeleton
   and evaluator (descriptions, as in `ThmTandonWidthT`), or canonical instances (`Enc.famT`).
5. The step *normal form* of the proof of thm:tandon-width is the construction `TW.normal`
   (`TWNormalFormR`); `TWZeroOneR` and `TWScaleR` carry its outcome (`TW.NF0`) to the normal form
   `TW.NF` that the later steps assume. `μ = 0` throughout (determined auxiliary variables;
   `rem:not-determined` is a remark).
6. The R statements of the corollaries reuse the constructions of batch 2 (`Comp.inst`, `Dir.inst`,
   `Dir.post`, `mvInterp`, `gamma`) on a component RCSP instance without further constraints (`CW.WComponentRCSPInstance.D0`),
   with the constraints outside `𝒞_∨` added as wide constraints; the deviations of `ThmComponentsR`
   and `ThmDirectedR` (padding variables, empty graphs kept) carry over.
-/
import PaperII.Spec.Batch1
import PaperII.Spec.Batch2
import PaperII.Spec.TandonWidth
import PaperII.Spec.VertexEncodingWide

namespace PaperII.Batch5

open RingCSPSpec PaperII.Batch1 PaperII.Batch2 PaperII.VEWide
/-! ## §1 The interface to Appendix A: `enc:reduction-fixed` and `enc:reduction`

The hypotheses (paper: "Data"), the instances `𝒬^A`, the output of a reduction algorithm, and the
properties `(F1)`, `(F2)` (resp. `(R1)`, `(R2)`) with the identity `enc:eq-fixed` (resp.
`enc:eq-reduction`) as predicates `FixedSpec`, `GenSpec` on a *given* reduction. Appendix A
(batches 6 to 8) defines the reductions explicitly and proves these predicates for them; until
then the predicates are hypotheses of `TWCountFixedR`/`TWCountGenR`, and the T forms
`EncReductionFixedT`/`EncReductionT` add `(F3)`/`(R3)` (time) for a reduction computed by the
time model. -/

namespace Enc

/-- The input of a reduction algorithm: the instance `𝓘_0` (an `OrderInst ℚ`), the set `U` of
variables and `μ'`. -/
structure RedInput where
  /-- The instance `𝓘_0`. -/
  I0 : OrderInst ℚ
  /-- The set `U`. -/
  U : Finset (Fin I0.n0)
  /-- The integer `μ' ≥ 0`. -/
  μ' : ℕ

namespace RedInput

variable (x : RedInput)

/-- The hypotheses of `enc:reduction-fixed` and `enc:reduction` ("Data") for fixed `B, C`: domains
in `{0, …, n0^C}`, further constraints on at most `B` variables (`InClass B C`), all constraint
values in `{0, 1}` (comparisons automatically; further constraints on the box of their scope, the
only assignments that `Z` sees), encoding length at most `n0^C`, and every `u ∈ U` with domain
`{0,1}`. -/
def Hyp (B C : ℕ) : Prop :=
  x.I0.InClass B C ∧ x.I0.encLen ≤ x.I0.n0 ^ C ∧
    (∀ c ∈ x.I0.further, ∀ a ∈ scopeBox c.scope x.I0.lo x.I0.hi, c.f a = 0 ∨ c.f a = 1) ∧
    ∀ u ∈ x.U, x.I0.lo u = 0 ∧ x.I0.hi u = 1

/-- `N = n0 + m0 + r` of `enc:reduction-fixed`. -/
def Nfix : ℕ := x.I0.n0 + x.I0.m0 + x.I0.r

/-- `N = n0 + r` of `enc:reduction`. -/
def Ngen : ℕ := x.I0.n0 + x.I0.r

/-- `λ = λ(n0 + r)` (both theorems). -/
def lamR : ℕ := lam (x.I0.n0 + x.I0.r)

/-- The elements of `U` in increasing order: `{0,1}^U` is read as `Fin |U| → Bool`. -/
noncomputable def uIso : Fin x.U.card ≃o {u // u ∈ x.U} := x.U.orderIsoOfFin rfl

/-- The restriction `φ|_U` of an integer assignment, read as bits (`1 ↦ true`). -/
noncomputable def restrictU (a : Fin x.I0.n0 → ℤ) : Fin x.U.card → Bool :=
  fun i => decide (a (x.uIso i).1 = 1)

/-- `Z_A(𝓘_0) = Σ_φ A(φ|_U) Π_c f_c(φ|_{S_c})`. -/
noncomputable def ZA (A : (Fin x.U.card → Bool) → ℕ) : ℚ :=
  ∑ a ∈ x.I0.assignments, (A (x.restrictU a) : ℚ) * x.I0.weight a

/-- A binary length of the input: the encoding of `𝓘_0`, the set `U` and `μ'`. -/
def size : ℕ := x.I0.encLen + x.U.card * (Nat.size x.I0.n0 + 1) + Nat.size x.μ' + 1

end RedInput

/-- An integral instance of Ring CSP with Boolean variables `Fin nX` among which the variables
`y_u` (`u ∈ U`, in the increasing order of `U`) are `y 0, …, y (nY - 1)`; constraint values in `ℤ`.
(`(F2)`/`(R2)`: every variable of the instances of the reductions has domain `{0,1}`.) -/
structure YInst where
  /-- Number of variables. -/
  nX : ℕ
  /-- Number of variables `y_u`. -/
  nY : ℕ
  /-- The variables `y_u`. -/
  y : Fin nY → Fin nX
  /-- The constraints. -/
  cons : List (BoolConstraint nX ℤ)

namespace YInst

variable (Q : YInst)

/-- The assignment of the `y_u` read off an assignment of all variables (`false` beyond `nY`). -/
def readY {k : ℕ} (φ : Fin Q.nX → Bool) : Fin k → Bool :=
  fun i => if h : (i : ℕ) < Q.nY then φ (Q.y ⟨i, h⟩) else false

/-- `Z(𝒬^A)`: `𝒬` with one more constraint, on the `y_u`, with function `A`. -/
def ZA {k : ℕ} (A : (Fin k → Bool) → ℕ) : ℤ :=
  ∑ φ : Fin Q.nX → Bool, (A (Q.readY φ) : ℤ) * (Q.cons.map fun c => c.f fun z => φ z).prod

/-- The number of scopes that contain the variable `z`. -/
def occ (z : Fin Q.nX) : ℕ := (Q.cons.filter fun c => decide (z ∈ c.scope)).length

/-- `(F2)`/`(R2)`, last sentence: the `y_u` are distinct, every `y_u` lies in exactly one scope and
every other variable in exactly two. -/
def TwoScopes : Prop :=
  Function.Injective Q.y ∧ ∀ z, Q.occ z = if ∃ i, Q.y i = z then 1 else 2

/-- The skeleton of `𝒬` (what `lem:network` reads from a description): numbers of variables, the
`y_u`, and the scopes as increasing lists. -/
noncomputable def skel : ℕ × ℕ × List ℕ × List (List ℕ) :=
  (Q.nX, Q.nY, List.ofFn fun i => (Q.y i : ℕ),
    Q.cons.map fun c => (c.scope.sort (· ≤ ·)).map Fin.val)

end YInst

/-- The output of the reduction of `enc:reduction-fixed`: `K`, and the classes `F ≥ 0`, each with
its list of pairs `(𝒬_{F,j}, cf_{F,j})`; an instance is given by its description (a word, decoded
by the reduction's decoder `dec : Word → YInst`). -/
structure FixedOut where
  /-- The integer `K ≥ 1`. -/
  K : ℕ
  /-- The classes `F` with their pairs (description, coefficient). -/
  classes : List (ℕ × List (Word × ℚ))

/-- All pairs of a fixed-graph output. -/
def FixedOut.pairs (o : FixedOut) : List (Word × ℚ) := o.classes.flatMap Prod.snd

/-- The output of the reduction of `enc:reduction`: `K`, and the exterior branches `𝔟`, each with
`H^out_𝔟` and its classes `(𝔟, F)` with their pairs. The branches serve only as indices. -/
structure GenOut where
  /-- The integer `K ≥ 1`. -/
  K : ℕ
  /-- The branches: `H^out_𝔟` and the classes `F` with their pairs. -/
  branches : List (ℕ × List (ℕ × List (Word × ℚ)))

/-- All pairs of a general-route output. -/
def GenOut.pairs (o : GenOut) : List (Word × ℚ) := o.branches.flatMap fun b => b.2.flatMap Prod.snd

/-- `⌊x⌉ = ⌊x + 1/2⌋`. -/
def rnd (q : ℚ) : ℤ := ⌊q + 1 / 2⌋

/-- A dyadic rational. -/
def Dyadic (q : ℚ) : Prop := ∃ (e : ℕ) (z : ℤ), q = z / 2 ^ e

/-- The sum `Σ_j cf_j Z(𝒬_j^A)` of one class. -/
def classSum (dec : Word → YInst) {k : ℕ} (A : (Fin k → Bool) → ℕ) (l : List (Word × ℚ)) : ℚ :=
  (l.map fun w => w.2 * ((dec w.1).ZA A : ℚ)).sum

/-- The right side of `enc:eq-fixed` with the values `Z(𝒬^A)` replaced by `val 𝒬` (so that the
same expression serves for the algorithm of `thm:tandon-width`, which obtains them otherwise). -/
def fixedRHS (o : FixedOut) (val : Word → ℤ) : ℤ :=
  (o.classes.map fun cl => (2 : ℤ) ^ cl.1 * rnd ((cl.2.map fun w => w.2 * (val w.1 : ℚ)).sum)).sum

/-- The right side of `enc:eq-reduction` with the values `Z(𝒬^A)` replaced by `val 𝒬`. -/
def genRHS (o : GenOut) (val : Word → ℤ) : ℤ :=
  (o.branches.map fun b => (b.2.map fun cl => (2 : ℤ) ^ cl.1 *
    (rnd ((cl.2.map fun w => w.2 * (val w.1 : ℚ)).sum) % 2 ^ (b.1 + 1))).sum).sum

/-- **The properties of `enc:reduction-fixed`** for a reduction `red` (with decoder `dec`), for fixed
`B, C`: constants `c`, `cp` (independent of `U` and `μ'`) such that for every input meeting the
hypotheses: `K ≥ 1`; for every `A : {0,1}^U → {0, …, 2^{μ'} - 1}` the identity `enc:eq-fixed` holds
and `0 ≤ Z(𝒬^A) < 2^K` for every pair; every coefficient is dyadic; `(F1)` the number of pairs is at
most `2^{c(N/log N + N^{1/2} λ log(N+μ') + 1)}`; `(F2)` `K ≤ c(Nλ + μ' + 1)`, every `𝒬` has its
`y_u` for `u ∈ U`, every `y_u` in exactly one scope and every other variable in exactly two, at most
`s = c((Nλ² + λμ')/log(2λ) + 1)` variables, and `s`, `K`, the number of constraints and the length of
the description at most `p = (n0 + μ' + 1)^{cp}`; and scopes of at most `N^{3/4 + ε}` variables for
every `ε > 0` and `N` large (`d ≤ N^{3/4+o(1)}`). The bound `β ≤ N^{3/4+o(1)}` on the evaluation
time is part of the T form. -/
def FixedSpec (B C : ℕ) (dec : Word → YInst) (red : RedInput → FixedOut) : Prop :=
  ∃ (c : ℝ) (cp : ℕ), 0 < c ∧
    (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ x : RedInput, x.Hyp B C → N0 ≤ x.Nfix →
      ∀ w ∈ (red x).pairs, ∀ cc ∈ (dec w.1).cons,
        (cc.scope.card : ℝ) ≤ (x.Nfix : ℝ) ^ ((3 : ℝ) / 4 + ε)) ∧
    ∀ x : RedInput, x.Hyp B C →
      1 ≤ (red x).K ∧
      (∀ A : (Fin x.U.card → Bool) → ℕ, (∀ a, A a < 2 ^ x.μ') →
        x.ZA A = (fixedRHS (red x) fun w => (dec w).ZA A : ℚ) ∧
        ∀ w ∈ (red x).pairs, 0 ≤ (dec w.1).ZA A ∧ (dec w.1).ZA A < 2 ^ (red x).K) ∧
      (((red x).pairs.length : ℝ) ≤ (2 : ℝ) ^ (c * ((x.Nfix : ℝ) / Real.logb 2 (x.Nfix + 2) +
        Real.sqrt x.Nfix * x.lamR * Real.logb 2 ((x.Nfix : ℝ) + x.μ' + 2) + 1))) ∧
      ((red x).K : ℝ) ≤ c * ((x.Nfix : ℝ) * x.lamR + x.μ' + 1) ∧
      (red x).K ≤ (x.I0.n0 + x.μ' + 1) ^ cp ∧
      ∀ w ∈ (red x).pairs, Dyadic w.2 ∧ (dec w.1).nY = x.U.card ∧ (dec w.1).TwoScopes ∧
        ((dec w.1).nX : ℝ) ≤ c * (((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ') /
          Real.logb 2 (2 * (x.lamR : ℝ)) + 1) ∧
        (dec w.1).nX ≤ (x.I0.n0 + x.μ' + 1) ^ cp ∧
        (dec w.1).cons.length ≤ (x.I0.n0 + x.μ' + 1) ^ cp ∧
        w.1.length ≤ (x.I0.n0 + x.μ' + 1) ^ cp

/-- **The properties of `enc:reduction`** for a reduction `red` (with decoder `dec`), for fixed
`B, C`, with `N = n0 + r`: as `FixedSpec`, with the identity `enc:eq-reduction` (every class sum
rounded and reduced modulo `2^{H^out_𝔟 + 1}`), `(R1)` the same count, and `(R2)` `K` and the number
of variables at most `c(Nλ² + λμ' + 1)`. -/
def GenSpec (B C : ℕ) (dec : Word → YInst) (red : RedInput → GenOut) : Prop :=
  ∃ (c : ℝ) (cp : ℕ), 0 < c ∧
    (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ x : RedInput, x.Hyp B C → N0 ≤ x.Ngen →
      ∀ w ∈ (red x).pairs, ∀ cc ∈ (dec w.1).cons,
        (cc.scope.card : ℝ) ≤ (x.Ngen : ℝ) ^ ((3 : ℝ) / 4 + ε)) ∧
    ∀ x : RedInput, x.Hyp B C →
      1 ≤ (red x).K ∧
      (∀ A : (Fin x.U.card → Bool) → ℕ, (∀ a, A a < 2 ^ x.μ') →
        x.ZA A = (genRHS (red x) fun w => (dec w).ZA A : ℚ) ∧
        ∀ w ∈ (red x).pairs, 0 ≤ (dec w.1).ZA A ∧ (dec w.1).ZA A < 2 ^ (red x).K) ∧
      (((red x).pairs.length : ℝ) ≤ (2 : ℝ) ^ (c * ((x.Ngen : ℝ) / Real.logb 2 (x.Ngen + 2) +
        Real.sqrt x.Ngen * x.lamR * Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2) + 1))) ∧
      ((red x).K : ℝ) ≤ c * ((x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' + 1) ∧
      (red x).K ≤ (x.I0.n0 + x.μ' + 1) ^ cp ∧
      ∀ w ∈ (red x).pairs, Dyadic w.2 ∧ (dec w.1).nY = x.U.card ∧ (dec w.1).TwoScopes ∧
        ((dec w.1).nX : ℝ) ≤ c * ((x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' + 1) ∧
        (dec w.1).nX ≤ (x.I0.n0 + x.μ' + 1) ^ cp ∧
        (dec w.1).cons.length ≤ (x.I0.n0 + x.μ' + 1) ^ cp ∧
        w.1.length ≤ (x.I0.n0 + x.μ' + 1) ^ cp

/-! ### No existential R form

`enc:reduction-fixed` and `enc:reduction` have no R statement in this batch: an R statement must fix
the construction (DESIGN.md §2.4), and the construction is Appendix A's. Batches 6 to 8 define the
explicit decoders and reductions (`decFixed B C`, `redFixed B C`, `decGen B C`, `redGen B C`, say) and
state, as the R statements of the two labels,
`∀ B C, 1 ≤ B → 1 ≤ C → FixedSpec B C (decFixed B C) (redFixed B C)` and the same with `GenSpec`.
`FixedSpec`/`GenSpec` above are the interface predicates (the R content of `(F1)`, `(F2)`, `(R1)`,
`(R2)` and the identities, quoted in the docstrings of the T forms below); `TWCountFixedR`,
`TWCountGenR` take them as hypotheses on a given reduction. Deviations of the predicates: `O(·)` as
constants `c`, `cp` before the input, with `+1` for small `N`; `o(1)` in `d` as "for every `ε > 0`,
`N ≥ N0(ε)`"; logarithms `log₂` of `N + 2`, `N + μ' + 2`; instances given by descriptions and a
decoder (decoding and evaluation time, `(F3)`/`(R3)` and `β`, are in the T forms); classes as a list;
`y mod 2^{H+1}` as `Int.emod`; the paragraph "Small `N`" is part of the proof. -/

/-! ### Time forms `(F3)`, `(R3)` -/

/-- The inputs of the T forms: inputs meeting the hypotheses, with `𝓘_0` canonical (finite inputs,
DESIGN.md §2.3). -/
def famT (B C : ℕ) : Set RedInput := {x | x.Hyp B C ∧ x.I0.Canonical}

/-- Computing the output of a fixed-graph reduction (all pairs, with their descriptions). -/
def fixedEnumProblem (red : RedInput → FixedOut) : Problem where
  Inp := RedInput
  Out := FixedOut
  spec := red
  size := RedInput.size

/-- Computing the output of a general-route reduction. -/
def genEnumProblem (red : RedInput → GenOut) : Problem where
  Inp := RedInput
  Out := GenOut
  spec := red
  size := RedInput.size

/-- Reading the skeleton of an instance from its description (with the input of the reduction). -/
noncomputable def skelProblem (dec : Word → YInst) : Problem where
  Inp := RedInput × Word
  Out := ℕ × ℕ × List ℕ × List (List ℕ)
  spec e := (dec e.2).skel
  size e := e.1.size + e.2.length

/-- Evaluating a constraint of a described instance, read over `ℤ/2^Kℤ` (output: the residue in
`{0, …, 2^K - 1}`), for the `K` of the reduction. -/
def evalProblem (dec : Word → YInst) (K : RedInput → ℕ) : Problem where
  Inp := Σ e : RedInput × Word, Σ i : Fin (dec e.2).cons.length,
    (↥((dec e.2).cons.get i).scope → Bool)
  Out := ℕ
  spec e := (((dec e.1.2).cons.get e.2.1).f e.2.2 % 2 ^ K e.1.1).toNat
  size e := e.1.1.size + e.1.2.length

/-- **enc:reduction-fixed**, all of it. Tier **T** (stated, not to be proved in this model). Does
not depend on `TandonHyp`.

Paper: "Let `𝓘_0`, `U` and `μ'` be as in the hypotheses above, let `N = n0 + m0 + r` and
`λ = λ(n0 + r)`. There is a reduction algorithm whose classes are integers `F ≥ 0`, with lists
`(𝒬_{F,j}, cf_{F,j})`, `j ∈ [M_F]`, such that for every `A : {0,1}^U → {0, …, 2^{μ'} - 1}`
`Z_A(𝓘_0) = Σ_F 2^F ⌊Σ_j cf_{F,j} Z(𝒬_{F,j}^A)⌉`, and (F1) there are
`2^{O(N/log N + N^{1/2} λ log(N+μ'))}` pairs in all; (F2) every `𝒬_{F,j}`, read over `ℤ/2^Kℤ`, is
an instance as in lem:network with `K = O(Nλ + μ')`, `s = O((Nλ² + λμ')/log(2λ))` variables, `d`
and `β` at most `N^{3/4+o(1)}` and `p = (n0 + μ')^{O(1)}`. Every variable has domain `{0,1}`; every
variable other than the `y_u` lies in exactly two scopes, and every `y_u` lies in exactly one; (F3)
The algorithm runs in space `(n0+μ')^{O(1)}` and in time
`(n0+μ')^{O(1)}` per pair", with `β ≤ N^{3/4+o(1)}` of (F2) (every value of a constraint is computed
from the description in time `2^β poly(p)`).

Formal: for fixed `B, C ≥ 1`, a decoder and a reduction with `FixedSpec B C`, and a constant `c`,
such that on canonical inputs meeting the hypotheses: the whole output is computed in time
`c (#pairs + 1)(n0 + μ' + 1)^c`; the skeleton of every described instance in time
`c (n0 + μ' + 1)^c`; and, for every `ε > 0`, every constraint value modulo `2^K` in time
`2^{N^{3/4+ε}} c_ε (n0 + μ' + 1)^{c_ε}`.

Deviations. (a) Space out of scope. (b) "One at a time" enumeration is read as computing the list of
all pairs within the sum of the per-pair times. (c) The skeleton (scopes) is computed from the
description in polynomial time, which lem:network needs (`LemNetworkTime`, finite inputs). (d)
`β ≤ N^{3/4+o(1)}` is read as `2^{N^{3/4+ε}}` with a constant depending on `ε` (this covers small
`N`). -/
def EncReductionFixedT (M : TimeModel) : Prop :=
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ (dec : Word → YInst) (red : RedInput → FixedOut),
    FixedSpec B C dec red ∧ ∃ c : ℝ, 0 < c ∧
      M.Within (fixedEnumProblem red) (famT B C)
        (fun x => c * (((red x).pairs.length : ℝ) + 1) * ((x.I0.n0 : ℝ) + x.μ' + 1) ^ c) ∧
      M.Within (skelProblem dec) {e | e.1 ∈ famT B C ∧ e.2 ∈ (red e.1).pairs.map Prod.fst}
        (fun e => c * ((e.1.I0.n0 : ℝ) + e.1.μ' + 1) ^ c) ∧
      ∀ ε : ℝ, 0 < ε → ∃ cε : ℝ, 0 < cε ∧
        M.Within (evalProblem dec fun x => (red x).K)
          {e | e.1.1 ∈ famT B C ∧ e.1.2 ∈ (red e.1.1).pairs.map Prod.fst}
          (fun e => (2 : ℝ) ^ ((e.1.1.Nfix : ℝ) ^ ((3 : ℝ) / 4 + ε)) *
            (cε * ((e.1.1.I0.n0 : ℝ) + e.1.1.μ' + 1) ^ cε))

/-- **enc:reduction**, all of it. Tier **T** (stated, not to be proved in this model). Does not
depend on `TandonHyp`.

Paper: "Let `𝓘_0`, `U` and `μ'` be as in the hypotheses above, let `N = n0 + r` and `λ = λ(N)`.
There is a reduction algorithm whose classes are pairs `(𝔟, F)` … and which also computes an integer
`H^out_𝔟 ≥ 0` for each `𝔟`, such that for every `A`
`Z_A(𝓘_0) = Σ_{(𝔟,F)} 2^F (⌊Σ_j cf_{𝔟,F,j} Z(𝒬_{𝔟,F,j}^A)⌉ mod 2^{H^out_𝔟 + 1})`, and (R1) …; (R2)
… with `K = O(Nλ² + λμ')`, `s = O(Nλ² + λμ')` variables …; (R3) The algorithm runs in space `(n0+μ')^{O(1)}` and in time
`(n0+μ')^{O(1)}` per pair plus `2^{O(τ̂(N))}` in all", with `β ≤ N^{3/4+o(1)}` of (R2).

Formal: as `EncReductionFixedT`, with `GenSpec`, `N = n0 + r`, and the additive term
`2^{c(τ̂(N)+1)}` in the time for the whole output.

Deviations: as in `EncReductionFixedT`. -/
def EncReductionT (M : TimeModel) : Prop :=
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ (dec : Word → YInst) (red : RedInput → GenOut),
    GenSpec B C dec red ∧ ∃ c : ℝ, 0 < c ∧
      M.Within (genEnumProblem red) (famT B C)
        (fun x => c * (((red x).pairs.length : ℝ) + 1) * ((x.I0.n0 : ℝ) + x.μ' + 1) ^ c +
          (2 : ℝ) ^ (c * (tauHat x.Ngen + 1))) ∧
      M.Within (skelProblem dec) {e | e.1 ∈ famT B C ∧ e.2 ∈ (red e.1).pairs.map Prod.fst}
        (fun e => c * ((e.1.I0.n0 : ℝ) + e.1.μ' + 1) ^ c) ∧
      ∀ ε : ℝ, 0 < ε → ∃ cε : ℝ, 0 < cε ∧
        M.Within (evalProblem dec fun x => (red x).K)
          {e | e.1.1 ∈ famT B C ∧ e.1.2 ∈ (red e.1.1).pairs.map Prod.fst}
          (fun e => (2 : ℝ) ^ ((e.1.1.Ngen : ℝ) ^ ((3 : ℝ) / 4 + ε)) *
            (cε * ((e.1.1.I0.n0 : ℝ) + e.1.1.μ' + 1) ^ cε))

end Enc

/-! ## §2 thm:tandon-width

The proof (`sec:wide-proof`) in five steps, each with its construction:
* *values `0` and `1`*: `TW.zeroOne` (new variables `⊥`, `b_{c,o}`), statement `TWZeroOneR`;
* *integer values*: `TW.scale` (`q_c f_c`), statement `TWScaleR`;
* *wide blocks*: the cut `TW.blk`, copy variables `TW.CVar`, block values `TW.Tval`, the function
  `A = TW.Afun`, and the union of an instance `𝒬` with the block constraints `TW.union`,
  statement `TWBlocksR`;
* *the count*: `Σ`, `μ'`, the call of the reductions and the congruence modulo `π`, statements
  `TWCountFixedR`, `TWCountGenR` (given `Enc.FixedSpec`, resp. `Enc.GenSpec`), the bound `enc:integer`
  (`TWIntegerBoundR`) and Chinese remaindering (`TWPrimesM`);
* *running time*: the exponent arithmetic `TWParamsM`.
The T statement is `ThmTandonWidthFull`, with the links `ThmTandonWidthFullImpliesT` (provable now)
and `ThmTandonWidthFromAppendixA`, `TandonFromAppendixA` (T level). -/

namespace TW

open Classical

/-- Largest width `B_w` of the wide constraints of an instance (`0` if there is none). -/
noncomputable def Bw (I : WideInst) : ℝ := (I.wide.map I.cwidth).foldr max 0

/-- The order types realised in the box of a scope, as comparison matrices (`Batch2.ltOn`). -/
noncomputable def types {n : ℕ} (s : Finset (Fin n)) (lo hi : Fin n → ℕ) :
    Finset (Fin n → Fin n → Bool) :=
  (scopeBox s lo hi).image (ltOn s)

/-- `f_c(o)`: the value of `f_c` on the order type `o` (on a box point of that type; `0` if none). -/
noncomputable def valOn {n : ℕ} (c : OrderConstraint n ℚ) (lo hi : Fin n → ℕ)
    (o : Fin n → Fin n → Bool) : ℚ :=
  if h : ∃ a ∈ scopeBox c.scope lo hi, ltOn c.scope a = o then c.f (Classical.choose h) else 0

section Normal

variable (I : WideInst)

/-- An auxiliary variable kept by the step *normal form*: at least two values and in some wide scope.
(The others have at most one value or lie in no scope.) -/
def keepA (y : Fin I.na) : Prop := 2 ≤ I.adom y ∧ ∃ c ∈ I.wide, y ∈ c.ascope

/-- The kept auxiliary variables. -/
abbrev KT := {y : Fin I.na // keepA I y}

/-- Number of kept auxiliary variables. -/
noncomputable def nk : ℕ := Fintype.card (KT I)

/-- A fixed numbering of the kept auxiliary variables. -/
noncomputable def kE : KT I ≃ Fin (nk I) := Fintype.equivFin _

/-- Domain sizes of the kept auxiliary variables, renumbered. -/
noncomputable def adomN (i : Fin (nk I)) : ℕ := I.adom ((kE I).symm i).1

/-- A wide constraint kept by the step *normal form*: a nonempty integer scope or a kept auxiliary
variable. -/
def keepC (c : WideConstraint I.ord.n0 I.na I.adom) : Prop :=
  c.iscope.Nonempty ∨ ∃ y ∈ c.ascope, keepA I y

/-- A wide constraint after the step *normal form*: the auxiliary variables with at most one value
are substituted (summed over their at most one value), the kept ones renumbered. -/
noncomputable def normW (c : WideConstraint I.ord.n0 I.na I.adom) :
    WideConstraint I.ord.n0 (nk I) (adomN I) :=
  { iscope := c.iscope
    ascope := Finset.univ.filter (fun i => ((kE I).symm i).1 ∈ c.ascope)
    f := fun a b' =>
      ∑ z : ((y : ↥c.ascope) → Fin (I.adom y)),
        if (∀ (y : ↥c.ascope) (h : keepA I y.1),
            (z y : ℕ) = (b' ⟨kE I ⟨y.1, h⟩, by simp⟩ : ℕ)) then c.f a z else 0 }

/-- **The step *normal form*** of the proof of thm:tandon-width: "substitute the auxiliary variables
with one value, then remove those in no scope and the constraints with empty scope". The order part
is unchanged; the auxiliary variables are the kept ones (`keepA`); the wide constraints are the kept
ones (`keepC`), with `normW`. -/
noncomputable def normal : WideInst :=
  ⟨I.ord, nk I, adomN I, (I.wide.filter (fun c => decide (keepC I c))).map (normW I)⟩

/-- The factor of the step *normal form*: the domain sizes of the auxiliary variables in no scope
times the (constant) values of the removed wide constraints, summed over their auxiliary variables
(which have at most one value each). -/
noncomputable def nfFactor : ℚ :=
  (∏ y ∈ Finset.univ.filter (fun y => ¬∃ c ∈ I.wide, y ∈ c.ascope), (I.adom y : ℚ)) *
    ((I.wide.filter (fun c => !decide (keepC I c))).map
      (fun c : WideConstraint I.ord.n0 I.na I.adom => ∑ z : ((y : ↥c.ascope) → Fin (I.adom y)), c.f (fun _ => 0) z)).prod

end Normal

section ZeroOne

variable (I : WideInst)

/-- The new variables `b_{c,o}` of the step *values `0` and `1`*: one for every further constraint
`c` (by its index) and every order type `o` realised in the box of its scope. -/
noncomputable def bList : List (Fin I.ord.further.length × (Fin I.ord.n0 → Fin I.ord.n0 → Bool)) :=
  (List.finRange I.ord.further.length).flatMap fun k =>
    (types (I.ord.further.get k).scope I.ord.lo I.ord.hi).toList.map fun o => (k, o)

/-- `n0` after the step: old variables, `⊥`, the `b_{c,o}`. -/
noncomputable def n0' : ℕ := I.ord.n0 + 1 + (bList I).length

/-- An old integer variable. -/
noncomputable def old (u : Fin I.ord.n0) : Fin (n0' I) := Fin.castLE (by unfold n0'; omega) u

/-- The variable `⊥` (domain `{0}`). -/
noncomputable def bot : Fin (n0' I) := ⟨I.ord.n0, by unfold n0'; omega⟩

/-- The variable `b_{c,o}` number `p` (domain `{0,1}`). -/
noncomputable def bvar (p : Fin (bList I).length) : Fin (n0' I) :=
  ⟨I.ord.n0 + 1 + p, by unfold n0'; have := p.isLt; omega⟩

/-- The order constraint of `b_{c,o}`: on `S_c ∪ {b_{c,o}, ⊥}`, value `1` if `⊥ < b_{c,o}` exactly
when `S_c` has type `o`, and `0` otherwise. -/
noncomputable def newOrd (p : Fin (bList I).length) : OrderConstraint (n0' I) ℚ :=
  ocOfLt ((I.ord.further.get ((bList I).get p).1).scope.image (old I) ∪ {bot I, bvar I p})
    fun lt => if (lt (bot I) (bvar I p) = true ↔
        ∀ u v : Fin I.ord.n0, lt (old I u) (old I v) = ((bList I).get p).2 u v) then 1 else 0

/-- The wide constraint of `b_{c,o}`: on `b_{c,o}` alone, value `1` at `0` and `f_c(o)` at `1`. -/
noncomputable def newWide (p : Fin (bList I).length) : WideConstraint (n0' I) I.na I.adom :=
  ⟨{bvar I p}, ∅, fun a _ => if a ⟨bvar I p, Finset.mem_singleton_self _⟩ = 1 then
    valOn (I.ord.further.get ((bList I).get p).1) I.ord.lo I.ord.hi ((bList I).get p).2 else 1⟩

/-- An old wide constraint on the new variables. -/
noncomputable def liftW (c : WideConstraint I.ord.n0 I.na I.adom) :
    WideConstraint (n0' I) I.na I.adom :=
  ⟨c.iscope.image (old I), c.ascope,
    fun a b => c.f (fun x => a ⟨old I x, Finset.mem_image_of_mem _ x.2⟩) b⟩

/-- **The step *values `0` and `1`*** of the proof of thm:tandon-width: add `⊥` (domain `{0}`) and,
for every further constraint `c` and order type `o` realised in its box, `b_{c,o}` (domain `{0,1}`)
with its order constraint `newOrd` and its wide constraint `newWide`; delete the further constraints
`c`; keep the comparisons, the auxiliary variables and the old wide constraints. -/
noncomputable def zeroOne : WideInst where
  ord :=
    { n0 := n0' I
      lo := fun k => if h : (k : ℕ) < I.ord.n0 then I.ord.lo ⟨k, h⟩ else 0
      hi := fun k => if h : (k : ℕ) < I.ord.n0 then I.ord.hi ⟨k, h⟩
        else if (k : ℕ) = I.ord.n0 then 0 else 1
      cmp := I.ord.cmp.map fun c => ⟨old I c.x, old I c.x', c.strict⟩
      further := (List.finRange (bList I).length).map (newOrd I) }
  na := I.na
  adom := I.adom
  wide := I.wide.map (liftW I) ++ (List.finRange (bList I).length).map (newWide I)

end ZeroOne

/-- **The step *integer values***: every wide constraint `f_c` replaced by `q_c f_c`. -/
def scale (I : WideInst) (q : Fin I.wide.length → ℕ) : WideInst :=
  ⟨I.ord, I.na, I.adom, List.ofFn fun i =>
    ⟨(I.wide.get i).iscope, (I.wide.get i).ascope, fun a b => (q i : ℚ) * (I.wide.get i).f a b⟩⟩

/-- The normal form in which the proof cuts the wide constraints into blocks (after the steps
*normal form*, *values `0` and `1`* and *integer values*): wide scopes have domain `{0,1}`
(`WellFormed`), auxiliary variables are determined, have at least two values and each lies in a
wide constraint, every wide constraint has a nonempty scope, every integer domain is nonempty, the
order constraints take only the values `0` and `1`, and the wide constraints take integer values at
the `{0,1}` assignments of their integer variables. -/
def NF (I : WideInst) : Prop :=
  I.WellFormed ∧ I.Determined ∧ (∀ y, 2 ≤ I.adom y) ∧ (∀ y, ∃ c ∈ I.wide, y ∈ c.ascope) ∧
    (∀ c ∈ I.wide, c.iscope.Nonempty ∨ c.ascope.Nonempty) ∧ (∀ u, I.ord.lo u ≤ I.ord.hi u) ∧
    (∀ c ∈ I.ord.further, ∀ a, c.f a = 0 ∨ c.f a = 1) ∧
    ∀ c ∈ I.wide, ∀ (a : ↥c.iscope → ℤ) b, (∀ u, a u = 0 ∨ a u = 1) → ∃ z : ℤ, c.f a b = z

/-- The outcome of the step *normal form* (the first six clauses of `NF`): well formed, determined,
every auxiliary variable has at least two values and lies in a wide constraint, every wide
constraint has a nonempty scope, every integer domain is nonempty. -/
def NF0 (I : WideInst) : Prop :=
  I.WellFormed ∧ I.Determined ∧ (∀ y, 2 ≤ I.adom y) ∧ (∀ y, ∃ c ∈ I.wide, y ∈ c.ascope) ∧
    (∀ c ∈ I.wide, c.iscope.Nonempty ∨ c.ascope.Nonempty) ∧ (∀ u, I.ord.lo u ≤ I.ord.hi u)

section Blocks

variable (I : WideInst)

/-- The variables that may lie in a wide constraint: integer and auxiliary. -/
abbrev Var := Fin I.ord.n0 ⊕ Fin I.na

/-- The variable `x` lies in the scope of the wide constraint `c`. -/
def inW (c : WideConstraint I.ord.n0 I.na I.adom) : Var I → Prop
  | .inl u => u ∈ c.iscope
  | .inr y => y ∈ c.ascope

/-- `|Dom_x|` (`2` for an integer variable of a wide scope). -/
def dsize : Var I → ℕ
  | .inl _ => 2
  | .inr y => I.adom y

/-- `⌈log₂ |Dom_x|⌉`, the length of the code of a value of `x`. -/
def nbits (x : Var I) : ℕ := Nat.clog 2 (dsize I x)

/-- `U`: the integer variables in wide constraints. -/
noncomputable def Uset : Finset (Fin I.ord.n0) :=
  Finset.univ.filter fun u => ∃ c ∈ I.wide, u ∈ c.iscope

/-- `J = ⌈min{L^{1/4}, L/B_w}⌉`. -/
noncomputable def J : ℕ := ⌈min (I.totalWidth ^ ((1 : ℝ) / 4)) (I.totalWidth / Bw I)⌉₊

/-- The bound `L/J + B_w` on the total width of a block. -/
noncomputable def cap : ℝ := I.totalWidth / J I + Bw I

/-- The greedy cut into longest intervals of total width at most `cap`: the block index of every
element, starting with block `j` and current width `acc`. -/
noncomputable def greedy (cap : ℝ) : List ℝ → ℕ → ℝ → List ℕ
  | [], _, _ => []
  | w :: ws, j, acc => if acc + w ≤ cap then j :: greedy cap ws j (acc + w)
      else (j + 1) :: greedy cap ws (j + 1) w

/-- The wide block of the `k`-th wide constraint (blocks `0, 1, …` in the order of the list). -/
noncomputable def blk (k : Fin I.wide.length) : ℕ :=
  (greedy (cap I) (I.wide.map I.cwidth) 0 0).getD k 0

/-- The number of wide blocks. -/
noncomputable def nBlocks : ℕ := (List.ofFn fun k => blk I k + 1).foldr max 0

/-- `𝒲_1, …, 𝒲_{h_x}`: the blocks that contain a constraint with `x` in its scope, in order. -/
noncomputable def blocksOf (x : Var I) : List ℕ :=
  (List.range (nBlocks I)).filter fun j => ∃ k, blk I k = j ∧ inW I (I.wide.get k) x

/-- `h_x`. -/
noncomputable def hh (x : Var I) : ℕ := (blocksOf I x).length

/-- The copy variables: for `x` and `i < h_x - 1`, the `⌈log₂|Dom_x|⌉` variables (domain `{0,1}`)
between `𝒲_{i+1}` and `𝒲_{i+2}` (blocks counted from `1` as in the paper). -/
abbrev CVar := Σ x : Var I, Fin (hh I x - 1) × Fin (nbits I x)

/-- The value carried by the copy variables of `x` number `i` (binary code). -/
noncomputable def code (ω : CVar I → Bool) (x : Var I) (i : ℕ) : ℕ :=
  if h : i < hh I x - 1 then ∑ j : Fin (nbits I x), if ω ⟨x, ⟨i, h⟩, j⟩ then 2 ^ (j : ℕ) else 0
  else 0

/-- The elements of `U` in increasing order (as in `Enc.RedInput.uIso`). -/
noncomputable def uIso : Fin (Uset I).card ≃o {u // u ∈ Uset I} := (Uset I).orderIsoOfFin rfl

/-- The value `0` or `1` that the variables `y_u` carry, for an assignment `a` of `U`. -/
noncomputable def yval (a : Fin (Uset I).card → Bool) (u : Fin I.ord.n0) : ℕ :=
  if h : u ∈ Uset I then (if a ((uIso I).symm ⟨u, h⟩) then 1 else 0) else 0

/-- The values that reach the block `j` for the variable `x`: its incoming copy variables, its
outgoing copy variables and, in its first block, `y_x` if `x ∈ U`. Empty exactly for internal
auxiliary variables. -/
noncomputable def cands (a : Fin (Uset I).card → Bool) (ω : CVar I → Bool) (j : ℕ) (x : Var I) :
    List ℕ :=
  let i := (blocksOf I x).idxOf j
  (if 0 < i then [code I ω x (i - 1)] else []) ++ (if i + 1 < hh I x then [code I ω x i] else []) ++
    (match x with
      | .inl u => if i = 0 then [yval I a u] else []
      | .inr _ => [])

/-- The value of `x` that the block `j` uses (the first value reaching it). -/
noncomputable def carried (a : Fin (Uset I).card → Bool) (ω : CVar I → Bool) (j : ℕ) (x : Var I) :
    ℕ :=
  (cands I a ω j x).headD 0

/-- All values reaching block `j` agree and are values of their variables. -/
def Consistent (a : Fin (Uset I).card → Bool) (ω : CVar I → Bool) (j : ℕ) : Prop :=
  ∀ x, j ∈ blocksOf I x → (∀ v ∈ cands I a ω j x, v = carried I a ω j x) ∧
    (cands I a ω j x ≠ [] → carried I a ω j x < dsize I x)

/-- The auxiliary variable `y` is internal to block `j` (`h_y = 1`, first block `j`). -/
def internal (j : ℕ) (y : Fin I.na) : Prop := blocksOf I (.inr y) = [j]

/-- The product of the wide constraints of block `j` at an integer assignment and an assignment of
the auxiliary variables. -/
noncomputable def blockProd (j : ℕ) (aI : Fin I.ord.n0 → ℤ) (b : (y : Fin I.na) → Fin (I.adom y)) :
    ℚ :=
  (((List.finRange I.wide.length).filter fun k => blk I k = j).map
    fun k => (I.wide.get k).f (fun z => aI z) (fun y => b y)).prod

/-- **`T_𝒲(ω)`** for the block `j` and the prime `π`: the residue in `{0, …, π - 1}` of the sum of
the product of its constraints over the assignments of its internal variables, the other variables
taking the values that their copy variables (or `y_u`) carry; `0` if these values disagree or are
not values. (The sum runs over all assignments `b` of the auxiliary variables with every
non-internal one fixed: to the carried value in the block, to `0` outside it.) -/
noncomputable def Tval (π : ℕ) (a : Fin (Uset I).card → Bool) (ω : CVar I → Bool) (j : ℕ) : ℕ :=
  if Consistent I a ω j then
    (⌊∑ b : (y : Fin I.na) → Fin (I.adom y),
        if (∀ y, ¬ internal I j y →
            (b y : ℕ) = if j ∈ blocksOf I (.inr y) then carried I a ω j (.inr y) else 0)
        then blockProd I j (fun u => (carried I a ω j (.inl u) : ℤ)) b else 0⌋ % (π : ℤ)).toNat
  else 0

/-- **`A(a) = Σ_ω Π_𝒲 T_𝒲(ω)`**, over the assignments `ω` of the copy variables, the `y_u` carrying
`a`. -/
noncomputable def Afun (π : ℕ) (a : Fin (Uset I).card → Bool) : ℕ :=
  ∑ ω : CVar I → Bool, ∏ j ∈ Finset.range (nBlocks I), Tval I π a ω j

/-- The integer assignment with `U` set by `a` and every other variable `0` (wide constraints read
only `U`). -/
noncomputable def aInt (a : Fin (Uset I).card → Bool) : Fin I.ord.n0 → ℤ := fun u => yval I a u

/-- `Σ_φ Π_{c wide} f_c(φ|_{S_c})` over the extensions `φ` of `a` to the auxiliary variables. -/
noncomputable def wideSum (a : Fin (Uset I).card → Bool) : ℚ :=
  ∑ b : (y : Fin I.na) → Fin (I.adom y), I.wideWeight (aInt I a) b

/-- The copy variables of block `j`: those between `j` and the next or the previous block of their
variable. -/
noncomputable def blockCopyScope (j : ℕ) : Finset (CVar I) :=
  Finset.univ.filter fun v => j ∈ blocksOf I v.1 ∧
    ((v.2.1 : ℕ) + 1 = (blocksOf I v.1).idxOf j ∨ (v.2.1 : ℕ) = (blocksOf I v.1).idxOf j)

/-- The `y_u` that block `j` reads (`u ∈ U` with first block `j`), by their index in `U`. -/
noncomputable def blockY (j : ℕ) : Finset (Fin (Uset I).card) :=
  Finset.univ.filter fun i => (blocksOf I (.inl ((uIso I) i).1)).head? = some j

/-- A numbering of the copy variables. -/
noncomputable def cEquiv : CVar I ≃ Fin (Fintype.card (CVar I)) := Fintype.equivFin _

/-- Lift an integral constraint to more variables (the first `nX` are the old ones). -/
def liftZ {nX : ℕ} (k : ℕ) (c : BoolConstraint nX ℤ) : BoolConstraint (nX + k) ℤ :=
  ⟨c.scope.map (Fin.castAddEmb k), fun b => c.f fun z => b ⟨Fin.castAdd k z.1,
    Finset.mem_map_of_mem _ z.2⟩⟩

/-- **The union of `𝒬` and the block constraints `c_𝒲`** (proof, *the count*): the variables of `𝒬`
(its `y_u` shared with the blocks) and the copy variables; the constraints of `𝒬` and, for every
block `j`, the constraint `c_𝒲` on its copy variables and the `y_u` it reads, with value `T_𝒲`. -/
noncomputable def union (π : ℕ) (Q : Enc.YInst) : BoolInst ℤ where
  nX := Q.nX + Fintype.card (CVar I)
  cons := Q.cons.map (liftZ _) ++ (List.range (nBlocks I)).map fun j =>
    let sc : Finset (Fin (Q.nX + Fintype.card (CVar I))) :=
      (blockCopyScope I j).image (fun v => Fin.natAdd Q.nX (cEquiv I v)) ∪
        (blockY I j).biUnion fun i =>
          if h : (i : ℕ) < Q.nY then {Fin.castAdd _ (Q.y ⟨i, h⟩)} else ∅
    ⟨sc, fun bb =>
      let φ : Fin (Q.nX + Fintype.card (CVar I)) → Bool := fun z => if h : z ∈ sc then bb ⟨z, h⟩ else false
      (Tval I π (fun i => if h : (i : ℕ) < Q.nY then φ (Fin.castAdd _ (Q.y ⟨i, h⟩)) else false)
        (fun v => φ (Fin.natAdd Q.nX (cEquiv I v))) j : ℤ)⟩

/-- The instance with `y_u` and no constraint (for the instance with the constraints `c_𝒲` alone,
the `y_u` summed over `{0,1}`). -/
def trivY (k : ℕ) : Enc.YInst := ⟨k, k, id, []⟩

/-- The occurrences of a variable in the scopes of a Boolean instance. -/
def occB {R : Type} (P : BoolInst R) (z : Fin P.nX) : ℕ :=
  (P.cons.filter fun c => decide (z ∈ c.scope)).length

end Blocks

/-- The output of the algorithm of thm:tandon-width for the prime `π` and the fixed-graph route: the
right side of `enc:eq-fixed`, every `Z(𝒬^A)` obtained as `Z` of the union modulo `2^K`. -/
noncomputable def outFixed (I : WideInst) (π : ℕ) (dec : Word → Enc.YInst) (o : Enc.FixedOut) : ℤ :=
  Enc.fixedRHS o fun w => (union I π (dec w)).Z % 2 ^ o.K

/-- The same for the general route (`enc:eq-reduction`). -/
noncomputable def outGen (I : WideInst) (π : ℕ) (dec : Word → Enc.YInst) (o : Enc.GenOut) : ℤ :=
  Enc.genRHS o fun w => (union I π (dec w)).Z % 2 ^ o.K

/-- `Σ`, the partition function of the constraints `c_𝒲` alone. -/
noncomputable def sigma (I : WideInst) (π : ℕ) : ℤ := (union I π (trivY (Uset I).card)).Z

/-- `μ' = ⌈log₂(1 + Σ)⌉`. -/
noncomputable def muP (I : WideInst) (π : ℕ) : ℕ := Nat.clog 2 (1 + (sigma I π).toNat)

/-- The input of the reductions: `𝓘_0` (integer variables and order constraints), `U`, `μ'`. -/
noncomputable def redInput (I : WideInst) (π : ℕ) : Enc.RedInput := ⟨I.ord, Uset I, muP I π⟩

end TW

open TW in
/-- **thm:tandon-width, step *normal form***. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "As in sec:prelim, substitute the auxiliary variables with one value, then remove
those in no scope and the constraints with empty scope, multiplying by their domain sizes and
values; if a domain is empty or a value is `0`, then `Z(𝓘) = 0`. Otherwise the auxiliary variables
stay determined, and every wide constraint has positive width, so there are at most `L` of them."

Formal: `Z(𝓘) = nfFactor 𝓘 · Z(normal 𝓘)`; `normal 𝓘` has the same order part, stays well formed,
stays determined if the factor is nonzero, has auxiliary variables with at least two values each in
some wide scope, wide constraints with nonempty scopes, the same total width and largest width, and
at most `L` wide constraints; an empty integer domain gives `Z(𝓘) = 0`.

Deviation. The paper's remark on `r ≤ n0^{O(1)}`, `m0 ≤ 2n0²` (repeated comparisons) is not part of
this statement; the order part is unchanged here. -/
def TWNormalFormR : Prop :=
  ∀ I : WideInst,
    I.Z = nfFactor I * (normal I).Z ∧ (normal I).ord = I.ord ∧
    (I.WellFormed → (normal I).WellFormed) ∧
    (I.Determined → nfFactor I ≠ 0 → (normal I).Determined) ∧
    (∀ y, 2 ≤ (normal I).adom y) ∧ (∀ y, ∃ c ∈ (normal I).wide, y ∈ c.ascope) ∧
    (∀ c ∈ (normal I).wide, c.iscope.Nonempty ∨ c.ascope.Nonempty) ∧
    (normal I).totalWidth = I.totalWidth ∧ Bw (normal I) = Bw I ∧
    ((normal I).wide.length : ℝ) ≤ (normal I).totalWidth ∧
    ((¬∀ u, I.ord.lo u ≤ I.ord.hi u) → I.Z = 0)

open TW in
/-- **thm:tandon-width, step *values `0` and `1`***. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "Add an integer variable `⊥` with domain `{0}`. For every order constraint `c` that is
not a comparison and every order type `o` of the assignments in `Dom(S_c)`, add an integer variable
`b_{c,o}` with domain `{0,1}`, an order constraint on `S_c ∪ {b_{c,o}, ⊥}` with value `1` if
`⊥ < b_{c,o}` exactly when `S_c` has type `o`, and `0` otherwise, and a wide constraint on `b_{c,o}`
with value `1` at `0` and, at `1`, the value `f_c(o)` …; then delete `c`. … `Z(𝓘)` is unchanged,
and every order constraint takes only the values `0` and `1`. With `t_B ≤ 3^{B²}` order types of
`B` variables, `S` grows at most by the factor `2t_B + 1` and `L` by `t_B S`; the new order
constraints have at most `B + 2` variables, and the new wide constraints have width `1`, … so the
largest width becomes `max{B_w, 1}` and `μ` does not grow."

Formal: for fixed `B`, `C`, `c` there is `c'` such that for every instance with `WellFormed`,
in the class `(B, C)` and encoding length `≤ n0^c`, `zeroOne I` has the same `Z`, is well formed,
keeps determined auxiliary variables, is in the class `(B + 2, C)` with encoding length
`≤ n0'^{c'}`, has only `0/1`-valued further constraints, the same comparisons, `n0' + r' ≤
(2·3^{B²} + 1)(n0 + r) + 1`, `n0' + r' ≥ n0 + r` if every domain is nonempty, total width between
`L` and `L + 3^{B²}(n0 + r)`, largest width at most `max{B_w, 1}`, and it keeps the outcome `NF0`
of the step *normal form*.

Deviations. (a) The `+1` in the bound on `n0' + r'` pays for `⊥` when `n0 + r = 0`. (b) `⊥` is added
even when there is no further constraint. -/
def TWZeroOneR : Prop :=
  ∀ B C c : ℕ, 1 ≤ B → ∃ c' : ℕ, ∀ I : WideInst, I.WellFormed → I.ord.InClass B C →
    I.ord.encLen ≤ I.ord.n0 ^ c →
    (zeroOne I).Z = I.Z ∧ (zeroOne I).WellFormed ∧ (I.Determined → (zeroOne I).Determined) ∧
    (zeroOne I).ord.InClass (B + 2) C ∧
    (zeroOne I).ord.encLen ≤ (zeroOne I).ord.n0 ^ c' ∧
    (∀ cc ∈ (zeroOne I).ord.further, ∀ a, cc.f a = 0 ∨ cc.f a = 1) ∧
    (zeroOne I).ord.m0 = I.ord.m0 ∧
    (zeroOne I).ord.n0 + (zeroOne I).ord.r ≤ (2 * 3 ^ (B ^ 2) + 1) * (I.ord.n0 + I.ord.r) + 1 ∧
    ((∀ u, I.ord.lo u ≤ I.ord.hi u) → I.ord.n0 + I.ord.r ≤ (zeroOne I).ord.n0 + (zeroOne I).ord.r) ∧
    I.totalWidth ≤ (zeroOne I).totalWidth ∧
    (zeroOne I).totalWidth ≤ I.totalWidth + 3 ^ (B ^ 2) * (I.ord.n0 + I.ord.r) ∧
    Bw (zeroOne I) ≤ max (Bw I) 1 ∧
    (NF0 I → NF0 (zeroOne I))

open TW in
/-- **thm:tandon-width, step *integer values***. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "Replace every wide constraint `f_c` by the integer-valued `q_c f_c`, with `q_c` its
common denominator, and divide by `q_𝓘 = Π_c q_c` at the end."

Formal: `Z(scale I q) = (Π_c q_c) Z(I)`, and the scaling keeps the order part, the scopes, the widths
and determinedness for `q_c ≥ 1`; from `NF0` (normal form), `0/1`-valued order constraints (values `0`
and `1`) and integer values of `q_c f_c` at the `{0,1}` assignments, `scale I q` is in the normal
form `NF`. -/
def TWScaleR : Prop :=
  ∀ (I : WideInst) (q : Fin I.wide.length → ℕ), (∀ i, 1 ≤ q i) →
    (scale I q).Z = (∏ i, (q i : ℚ)) * I.Z ∧ (scale I q).ord = I.ord ∧
    (scale I q).totalWidth = I.totalWidth ∧ Bw (scale I q) = Bw I ∧
    (I.WellFormed → (scale I q).WellFormed) ∧ (I.Determined → (scale I q).Determined) ∧
    (NF0 I → (∀ c ∈ I.ord.further, ∀ a, c.f a = 0 ∨ c.f a = 1) →
      (∀ i (a : ↥(I.wide.get i).iscope → ℤ) b, (∀ u, a u = 0 ∨ a u = 1) →
        ∃ z : ℤ, (q i : ℚ) * (I.wide.get i).f a b = z) →
      NF (scale I q))

open TW in
/-- **thm:tandon-width, step *wide blocks***. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "Let `J = ⌈min{L^{1/4}, L/B_w}⌉`, and cut the wide constraints, in a fixed order, into
at most `J` intervals of total width at most `L/J + B_w` each … Encode the values of a variable `x`
… by `⌈log|Dom_x|⌉ ≤ 2w(x)` bits. … Every wide block `𝒲` becomes one constraint `c_𝒲` … At an
assignment `ω` of these variables, `c_𝒲` has the value `T_𝒲(ω) ∈ {0, …, π-1}` … so there are at most
`2L` of these variables. The scope of `c_𝒲` … has at most `4(L/J + B_w)` variables … For an
assignment `a` of `U`, let `A(a) = Σ_ω Π_𝒲 T_𝒲(ω)` … so
`A(a) ≡ Σ_φ Π_{c wide} q_c f_c(φ|_{S_c}) (mod π)` … So at most `2^μ` assignments `ω` contribute, and
`0 ≤ A(a) ≤ 2^μ (π-1)^J`" (here `μ = 0`: the auxiliary variables are determined), and, in *the
count*, "summing over the copy variables first shows that this partition function is `Z(𝒬^A)`. By
(R2) and (F2), every `y_u` lies in exactly one scope of `𝒬`, and otherwise only in the scope of
`c_{𝒲_1}` … so the union is as in lem:network".

Formal: for an instance in the normal form `NF` with `L > 0` and every `π ≥ 2`: (B1) `A(a) ≡
wideSum a (mod π)`; (B2) `A(a) ≤ (π-1)^J`; (B3) at most `J` blocks, each of total width at most
`L/J + B_w`; (B4) at most `2L` copy variables and `y_u` together, every `c_𝒲` on at most
`4(L/J + B_w)` variables, and `Σ = Z(c_𝒲 alone) = Σ_a A(a)`; (B5) for every instance `𝒬` whose
`y_u` are the elements of `U` and which satisfies the last sentence of `(F2)`, `Z(union) = Z(𝒬^A)`,
every variable of the union lies in at most two scopes, and the union has `nX(𝒬) +` (number of copy
variables) variables and one constraint more per block. -/
def TWBlocksR : Prop :=
  ∀ (I : WideInst) (π : ℕ), NF I → 0 < I.totalWidth → 2 ≤ π →
    (∀ a, ∃ z : ℤ, (Afun I π a : ℚ) - wideSum I a = π * z) ∧
    (∀ a, Afun I π a ≤ (π - 1) ^ J I) ∧
    nBlocks I ≤ J I ∧
    (∀ j < nBlocks I, (((List.finRange I.wide.length).filter fun k => blk I k = j).map
        fun k => I.cwidth (I.wide.get k)).sum ≤ cap I) ∧
    ((Fintype.card (CVar I) + (Uset I).card : ℕ) : ℝ) ≤ 2 * I.totalWidth ∧
    (∀ j < nBlocks I, (((blockCopyScope I j).card + (blockY I j).card : ℕ) : ℝ) ≤ 4 * cap I) ∧
    sigma I π = ∑ a, (Afun I π a : ℤ) ∧
    ∀ Q : Enc.YInst, Q.nY = (Uset I).card → Q.TwoScopes →
      (union I π Q).Z = Q.ZA (Afun I π) ∧ (∀ z, occB (union I π Q) z ≤ 2) ∧
      (union I π Q).nX = Q.nX + Fintype.card (CVar I) ∧
      (union I π Q).cons.length = Q.cons.length + nBlocks I

open TW in
/-- **thm:tandon-width, step *the count*, fixed route** (through enc:reduction-fixed), conditional on
`Enc.FixedSpec` for a given reduction (batches 6 to 8 state it for the explicit construction). Tier **R**. Does not depend
on `TandonHyp`.

Paper's proof: "For every prime `π`, it first computes the partition function of the instance with
the constraints `c_𝒲` alone, with the `y_u` summed over `{0,1}`, by lem:network modulo
`2^{2L + J⌈log π⌉ + 1}`; this is exact … The result is `Σ = Σ_a A(a)` … Let `μ' = ⌈log(1+Σ)⌉`. Then
`A(a) ≤ Σ < 2^{μ'}` for every `a` … Let `𝓘_0` consist of the integer variables and the order
constraints …; it satisfies the hypotheses of enc:uses with `B + 2` in place of `B` and a larger
`C`. For the first bound, run the algorithm of enc:reduction … and for the second that of
enc:reduction-fixed … and output the right side of (enc:eq-reduction), respectively (enc:eq-fixed),
which is `Z_A(𝓘_0)`. In both, answer an instance `𝒬` by the partition function of the union of `𝒬`
and the constraints `c_𝒲` … computed modulo `2^K` … By the congruence for `A(a)`,
`Z_A(𝓘_0) ≡ q_𝓘 Z(𝓘) (mod π)`."

Formal (fixed route): for fixed `B, C, c` there is `C'` such that for every reduction with
`FixedSpec (B+2) C'`, every (scaled) instance in the normal form `NF`, in the class `(B + 2, C)` with
encoding length `≤ n0^c`, and every prime `π`: `0 ≤ Σ < 2^{⌈2L⌉ + J⌈log₂ π⌉ + 1}`; `A(a) < 2^{μ'}`
for every `a`; the input `(𝓘_0, U, μ')` meets the hypotheses `(B + 2, C')`; and the output `outFixed`
(the right side of (enc:eq-fixed) with `Z(𝒬^A)` replaced by `Z(union) mod 2^K`) is congruent to
`Z(𝓘)` modulo `π`. `TWCountGenR` is the general route.

Deviations. (a) The instance is the scaled one (`q_𝓘 = 1`); `TWScaleR` gives the factor `q_𝓘`. (b)
The case `L = 0` needs no separate treatment here: with no wide constraint there is no block, `U` is
empty and `A = 1` (the paper takes `μ' = 1`; here `μ' = ⌈log₂ 2⌉ = 1` as well). (c) The paper's step
is split into the fixed route (`TWCountFixedR`) and the general route (`TWCountGenR`). -/
def TWCountFixedR : Prop :=
  ∀ B C c : ℕ, 1 ≤ B → 1 ≤ C → ∃ C' : ℕ,
    ∀ (decF : Word → Enc.YInst) (redF : Enc.RedInput → Enc.FixedOut),
    Enc.FixedSpec (B + 2) C' decF redF →
    ∀ I : WideInst, NF I → I.ord.InClass (B + 2) C → I.ord.encLen ≤ I.ord.n0 ^ c →
    ∀ π : ℕ, π.Prime →
      0 ≤ sigma I π ∧ sigma I π < 2 ^ (⌈2 * I.totalWidth⌉₊ + J I * Nat.clog 2 π + 1) ∧
      (∀ a, Afun I π a < 2 ^ muP I π) ∧ (redInput I π).Hyp (B + 2) C' ∧
      (∃ z : ℤ, (outFixed I π decF (redF (redInput I π)) : ℚ) - I.Z = π * z)

open TW in
/-- **thm:tandon-width, step *the count*, general route** (through enc:reduction), conditional on
`Enc.GenSpec` for a given reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: as for `TWCountFixedR`, "For the first bound, run the algorithm of enc:reduction …
and output the right side of (enc:eq-reduction) … `Z_A(𝓘_0) ≡ q_𝓘 Z(𝓘) (mod π)`."

Formal: as `TWCountFixedR`, with `GenSpec (B+2) C'` and the output `outGen`. Deviations as there. -/
def TWCountGenR : Prop :=
  ∀ B C c : ℕ, 1 ≤ B → 1 ≤ C → ∃ C' : ℕ,
    ∀ (decG : Word → Enc.YInst) (redG : Enc.RedInput → Enc.GenOut),
    Enc.GenSpec (B + 2) C' decG redG →
    ∀ I : WideInst, NF I → I.ord.InClass (B + 2) C → I.ord.encLen ≤ I.ord.n0 ^ c →
    ∀ π : ℕ, π.Prime →
      0 ≤ sigma I π ∧ sigma I π < 2 ^ (⌈2 * I.totalWidth⌉₊ + J I * Nat.clog 2 π + 1) ∧
      (∀ a, Afun I π a < 2 ^ muP I π) ∧ (redInput I π).Hyp (B + 2) C' ∧
      (∃ z : ℤ, (outGen I π decG (redG (redInput I π)) : ℚ) - I.Z = π * z)

open TW in
/-- **thm:tandon-width, the bound (enc:integer)**. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "As the order constraints take the values `0` and `1`, `q_𝓘 Z(𝓘)` is a sum, over the
assignments of all variables, of products of the integers `q_c f_c`, at most `L` of them. The integer
variables have at most `n0^C + 1` values each, the auxiliary variables at most `2^L` assignments in
all, as each lies in a wide constraint, and a value `q_c f_c(a)` … has `(n0+L)^{O(1)}` bits, so
`|q_𝓘 Z(𝓘)| ≤ (n0^C + 1)^{n0} 2^L (2^{(n0+L)^{O(1)}})^L = 2^{(n0+L)^{O(1)}}`."

Formal: for fixed `C` and `c` there is `c'` such that every instance in the normal form `NF` with
domains in `{0, …, n0^C}` and wide values of absolute value at most `2^{(n0+L+1)^c}` at the
assignments with wide-scope integer variables in `{0,1}` (the only ones that enter `Z` under `NF`) has
`|Z| ≤ 2^{(n0+L+1)^{c'}}`. -/
def TWIntegerBoundR : Prop :=
  ∀ C c : ℕ, ∃ c' : ℕ, ∀ I : WideInst, NF I → (∀ u, I.ord.hi u ≤ I.ord.n0 ^ C) →
    (∀ cc ∈ I.wide, ∀ (a : ↥cc.iscope → ℤ) b, (∀ u, a u = 0 ∨ a u = 1) →
      |(cc.f a b : ℝ)| ≤ (2 : ℝ) ^ (((I.ord.n0 : ℝ) + I.totalWidth + 1) ^ (c : ℝ))) →
    |(I.Z : ℝ)| ≤ (2 : ℝ) ^ (((I.ord.n0 : ℝ) + I.totalWidth + 1) ^ (c' : ℝ))

/-- **thm:tandon-width, Chinese remaindering**. Tier **M**. Does not depend on `TandonHyp`.

Paper's proof: "As `P` distinct primes have product at least `2^P`, and the `P`th prime is less than
`P(ln P + ln ln P)` for `P ≥ 6`, the first `(n0+L)^{O(1)}` primes are `(n0+L)^{O(1)}` and have
product above `2|q_𝓘 Z(𝓘)|`; Chinese remaindering over them gives `q_𝓘 Z(𝓘)` as the residue of least
absolute value."

Formal: the product of the first `P` primes is at least `2^P`; the prime number `P` (counted from `0`)
is at most `(P + 2)²`; and an integer `z` with `2|z|` below the product of a set of primes is
determined by its residues modulo these primes.

Deviation. The polynomial bound `(P+2)²` replaces the sharper `P(ln P + ln ln P)`; the proof needs
only that the first `(n0+L)^{O(1)}` primes are `(n0+L)^{O(1)}`. -/
def TWPrimesM : Prop :=
  (∀ P : ℕ, 2 ^ P ≤ ∏ i ∈ Finset.range P, Nat.nth Nat.Prime i) ∧
    (∀ P : ℕ, Nat.nth Nat.Prime P ≤ (P + 2) ^ 2) ∧
    ∀ (ps : Finset ℕ) (z z' : ℤ), (∀ p ∈ ps, p.Prime) →
      2 * |z| < ∏ p ∈ ps, (p : ℤ) → 2 * |z'| < ∏ p ∈ ps, (p : ℤ) →
      (∀ p ∈ ps, z ≡ z' [ZMOD p]) → z = z'

/-- **thm:tandon-width, the block count and the scope bound**. Tier **M**. Does not depend on
`TandonHyp`.

Paper's proof: "`L/J + B_w ≤ 2 max{L^{3/4}, B_w}` by the choice of `J`", and
"`λ J ⌈log π⌉ = O(λ L^{1/4} log(n0+L))`" with `J ≤ L^{1/4} + 1`.

Formal: for `L > 0`, `B_w ≥ 1` with `B_w ≤ L`, `J = ⌈min{L^{1/4}, L/B_w}⌉` satisfies `1 ≤ J ≤
L^{1/4} + 1` and `L/J + B_w ≤ 2 max{L^{3/4}, B_w}`. -/
def TWBlockCountM : Prop :=
  ∀ L Bw : ℝ, 0 < L → 1 ≤ Bw → Bw ≤ L →
    let J : ℕ := ⌈min (L ^ ((1 : ℝ) / 4)) (L / Bw)⌉₊
    1 ≤ J ∧ (J : ℝ) ≤ L ^ ((1 : ℝ) / 4) + 1 ∧
    L / J + Bw ≤ 2 * max (L ^ ((3 : ℝ) / 4)) Bw

/-- **thm:tandon-width, running-time arithmetic**. Tier **M**. Does not depend on `TandonHyp`.

Paper's proof (*Running time*): with `s_⋆ = Nλ²` (first bound, `N = n0 + r = S`) or
`s_⋆ = Nλ²/log(2λ)` (second bound, `N = n0 + m0 + r`), `λ = λ(n0 + r)`, `B' = max{B_w, 1}`,
`E = (s_⋆ + L)/√ℓ_w(S, L, B')` (`μ = 0`): a union has `s ≤ c_1(s_⋆ + L)` variables with `s ≥ N + L`,
scope size `d` and evaluation exponent `β` at most `D = c max{N^{4/5}, L^{3/4}, B'}`, so lem:network
takes time `2^{β + O(s/√log(2+s/d))} = 2^{O(E)}`; "a polynomial in `n0 + L` is `2^{O(E)}`"; the
number of instances `2^{O(N/log N + N^{1/2} λ log(N+L))}` (with `μ' = O(N+L)`) is `2^{O(E)}`; and,
for the first bound, `2^{O(τ̂(N))}` is `2^{O(E)}`.

Formal: for every `c0 ≥ 1` a constant `K` such that for all `S ≤ N ≤ c0 S^{c0}` (`S ≥ 1`), `L ≥ 0`,
`0 ≤ B_w ≤ max{L, 1}`, `μ' ≤ c0(N + L + 1)`, `s ≥ N + L`, `d ≥ 1`, `β ≥ 0`, with `d, β ≤
c0 max{N^{4/5}, L^{3/4}, max{B_w, 1}}`: for the first bound (`N = S`, `s ≤ c0(Sλ² + L)`) and
`E = EWr S L B'`, and for the second (`s ≤ c0(Nλ²/log₂(2λ) + L)`) and `E = EW'r N S L B'`, each of
`β + s/√log₂(2 + s/d)`, `log₂(N + L + 2)`, `N/log₂(N+2) + √N λ log₂(N + μ' + 2)` is at most
`K(E + 1)`; and `τ̂(S) ≤ K(E + 1)` for the first.

Deviations. `O(·)` as a constant `K` with `+1`; `log` of `N + 2`, `N + μ' + 2`, `N + L + 2` (the same
up to constants); the hypothesis `N ≤ c0 S^{c0}` stands for the paper's `m0 ≤ 2n0²` (any polynomial
bound gives `λ(N) = Θ(λ(S))`). -/
def TWParamsM : Prop :=
  ∀ c0 : ℝ, 1 ≤ c0 → ∃ K : ℝ, 0 < K ∧
    ∀ (S N : ℕ) (L Bw s d β μ' : ℝ), 1 ≤ S → S ≤ N → (N : ℝ) ≤ c0 * (S : ℝ) ^ c0 → 0 ≤ L →
      0 ≤ Bw → Bw ≤ max L 1 → 0 ≤ μ' → μ' ≤ c0 * ((N : ℝ) + L + 1) → (N : ℝ) + L ≤ s →
      1 ≤ d → 0 ≤ β →
      d ≤ c0 * max (max ((N : ℝ) ^ ((4 : ℝ) / 5)) (L ^ ((3 : ℝ) / 4))) (max Bw 1) →
      β ≤ c0 * max (max ((N : ℝ) ^ ((4 : ℝ) / 5)) (L ^ ((3 : ℝ) / 4))) (max Bw 1) →
      let lamS : ℝ := lam S
      let cnt : ℝ := (N : ℝ) / Real.logb 2 (N + 2) + Real.sqrt N * lamS * Real.logb 2 (N + μ' + 2)
      (N = S → s ≤ c0 * ((S : ℝ) * lamS ^ 2 + L) →
        let E := EWr S L (max Bw 1)
        β + s / Real.sqrt (Real.logb 2 (2 + s / d)) ≤ K * (E + 1) ∧
          Real.logb 2 (N + L + 2) ≤ K * (E + 1) ∧ cnt ≤ K * (E + 1) ∧ tauHat S ≤ K * (E + 1)) ∧
      (s ≤ c0 * ((N : ℝ) * lamS ^ 2 / Real.logb 2 (2 * lamS) + L) →
        let E := EW'r N S L (max Bw 1)
        β + s / Real.sqrt (Real.logb 2 (2 + s / d)) ≤ K * (E + 1) ∧
          Real.logb 2 (N + L + 2) ≤ K * (E + 1) ∧ cnt ≤ K * (E + 1))

/-- **thm:tandon-width** (order constraints and wide constraints), in full. Tier **T** (stated, not
to be proved in this model). Does not depend on `TandonHyp` (paper, "No circularity": the proof uses
neither thm:tandon nor Tandon's theorem); its proof uses `enc:reduction-fixed`, `enc:reduction`
and lem:network (see `ThmTandonWidthFromAppendixA`).

Paper: "Let `B ≥ 1` and `C ≥ 1` be fixed. Let `𝓘` be an instance as in def:wide with determined
auxiliary variables and `n0` integer variables, each with an interval of integers between `0` and
`n0^C` as its domain. Let its order constraints be `m0` comparisons and `r` further constraints on
at most `B` variables each, with a binary encoding of length `n0^{O(1)}`, and let `S = n0 + r`. Let
its wide constraints have total width `L` and largest width `B_w`, and let them be given by a
description of length `(n0+L)^{O(1)}` that lists, for every wide constraint `c`, its scope, the
domain size of each auxiliary variable `x` in it, with domain `{0, …, |Dom_x| - 1}`, and an integer
`q_c ≥ 1` of `(n0+L)^{O(1)}` bits such that `q_c f_c` takes integer values, and from which every
value `q_c f_c(a)` is computed in time `(n0+L)^{O(1)}`. Then `Z(𝓘)` can be computed in space
`(n0+L)^{O(1)}`, in time `2^{O(E_w)}` and in time `2^{O(E'_w(S+m0))}`. If `B_w ≤ (S+L)^{1-ε}` for a
fixed `ε > 0`, then, by lem:wide-exponents, these times are `2^{O(τ̂(S)+L/√log(2+L))}` and
`2^{O(τ(S+m0)+L/√log(2+L))}`."

Formal: the two bounds of `ThmTandonWidthT` (same descriptions, hypotheses and constants), and, for
every `ε > 0`, a constant `K` (depending also on `ε`) with the two bounds of the last sentence on the
families of valid descriptions with `B_w ≤ (S+L)^{1-ε}`.

Deviations: those of `ThmTandonWidthT` (a)–(g) (file `TandonWidth.lean`). -/
def ThmTandonWidthFull (M : TimeModel) : Prop :=
  ∀ B C c : ℕ, 1 ≤ B → 1 ≤ C → ∀ K' : ℝ,
    (∃ K : ℝ, 0 < K ∧ ∀ D : WideDescs, D.Valid B C c →
      M.Within D.skelProblem D.dom (fun x => K' * D.par x ^ c) →
      M.Within D.evalProblem {e | e.1 ∈ D.dom} (fun e => K' * D.par e.1 ^ c) →
      M.Within D.zProblem D.dom
          (fun x => (2 : ℝ) ^ (K * (EWr (D.S x) (D.L x) (D.Bw x) + 1))) ∧
        M.Within D.zProblem D.dom
          (fun x => (2 : ℝ) ^ (K * (EW'r (D.S x + (D.inst x).ord.m0) (D.S x) (D.L x) (D.Bw x) + 1)))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ D : WideDescs, D.Valid B C c →
      (∀ x ∈ D.dom, D.Bw x ≤ ((D.S x : ℝ) + D.L x) ^ (1 - ε)) →
      M.Within D.skelProblem D.dom (fun x => K' * D.par x ^ c) →
      M.Within D.evalProblem {e | e.1 ∈ D.dom} (fun e => K' * D.par e.1 ^ c) →
      M.Within D.zProblem D.dom
          (fun x => (2 : ℝ) ^ (K * (tauHat (D.S x) +
            D.L x / Real.sqrt (Real.logb 2 (2 + D.L x)) + 1))) ∧
        M.Within D.zProblem D.dom
          (fun x => (2 : ℝ) ^ (K * (tau (D.S x + (D.inst x).ord.m0) +
            D.L x / Real.sqrt (Real.logb 2 (2 + D.L x)) + 1)))

/-- **Link (a)**: the full statement implies the approved hypothesis `ThmTandonWidthT` used by
batches 2 and 3. Provable now (projection). -/
def ThmTandonWidthFullImpliesT : Prop := ∀ M : TimeModel, ThmTandonWidthFull M → ThmTandonWidthT M

/-- **thm:tandon-width from Appendix A**: the T content of the proof in `sec:wide-proof`, with the
two Appendix A reductions and lem:network (T forms) as named hypotheses. Tier **T** (needs closure
laws of a machine model; not provable for an abstract `TimeModel`). A function of the model, to be
proved for a concrete machine model. -/
def ThmTandonWidthFromAppendixA (M : TimeModel) : Prop :=
  LemNetworkTime M → Enc.EncReductionFixedT M → Enc.EncReductionT M →
    ThmTandonWidthFull M

/-- An instance of thm:tandon as an instance of def:wide without auxiliary variables and wide
constraints. -/
def toWide (I : OrderInst ℚ) : WideInst := ⟨I, 0, Fin.elim0, []⟩

/-- **thm:tandon as the case `L = 0` of thm:tandon-width**, reduction. Tier **R**. Does not depend
on `TandonHyp`.

Paper (sec:wide and Appendix A, introduction): the technical report proves thm:tandon "through
[enc:reduction-fixed, enc:reduction] and thm:tandon-width"; an instance of thm:tandon is an instance
of def:wide with no wide constraint (`L = 0`, `B_w = 0`), and with `ε = 1/2` lem:wide-exponents
turns `E_w`, `E'_w(S+m0)` into `O(τ̂(S))`, `O(τ(S+m0))`.

Formal: `toWide I` has the same `Z`, is well formed, has determined auxiliary variables, total width
`0` and largest width `0`. -/
def TandonViaWidthR : Prop :=
  ∀ I : OrderInst ℚ, (toWide I).Z = I.Z ∧ (toWide I).WellFormed ∧ (toWide I).Determined ∧
    (toWide I).totalWidth = 0 ∧ TW.Bw (toWide I) = 0

/-- **Link (d)**: `thm:tandon` (`TandonHyp`) from the two Appendix A reductions, lem:network and
lem:truncation (through thm:tandon-width with `L = 0`, `TandonViaWidthR` and `LemWideExponents`).
Tier **T** (needs a machine model, like `ThmTandonWidthFromAppendixA`). lem:truncation enters only
through the proofs of the reductions (batches 6 to 8); it is listed because the paper's "No
circularity" paragraph names it. A function of the model, to be proved for a concrete machine
model. -/
def TandonFromAppendixA (M : TimeModel) : Prop :=
  LemTruncation → LemNetworkTime M → Enc.EncReductionFixedT M →
    Enc.EncReductionT M → TandonHyp M

/-! ## §3 cor:components-width -/

namespace CW

open Classical

/-- The data of cor:components-width: Boolean variables `Fin nX`, which are exactly `X_∨` (vertex
variables and clause variables, `XVeeExact`); auxiliary variables `Fin na` with domains
`Fin (adom y)` (the variables of `X` outside `X_∨`); the constraints outside `𝒞_∨` (wide constraints,
`VEWide.WCons`); the clauses `𝒞_∨`; `t` graphs with vertex variables. -/
structure WComponentRCSPInstance (t : ℕ) where
  /-- Number of variables of `X_∨`. -/
  nX : ℕ
  /-- Number of other variables. -/
  na : ℕ
  /-- Their domain sizes. -/
  adom : Fin na → ℕ
  /-- The constraints outside `𝒞_∨`. -/
  wide : List (WCons nX na adom)
  /-- The clauses `𝒞_∨`. -/
  clauses : List (Clause nX)
  /-- Numbers of vertices. -/
  nv : Fin t → ℕ
  /-- The graphs. -/
  G : (i : Fin t) → SimpleGraph (Fin (nv i))
  /-- Decidable adjacency. -/
  dec : ∀ i, DecidableRel (G i).Adj
  /-- The variable of each vertex. -/
  var : (i : Fin t) → Fin (nv i) → Fin nX

namespace WComponentRCSPInstance

variable {t : ℕ} (A : WComponentRCSPInstance t)

/-- `n = n_1 + ⋯ + n_t`. -/
def n : ℕ := ∑ i, A.nv i

/-- `m = m_1 + ⋯ + m_t`. -/
noncomputable def m : ℕ := ∑ i, (A.G i).edgeSet.ncard

/-- `S = n + |X_∨|`. -/
def S : ℕ := A.n + A.nX

/-- The Boolean variables are exactly `X_∨`. -/
def XVeeExact : Prop :=
  ∀ x : Fin A.nX, (∃ i v, A.var i v = x) ∨ ∃ c ∈ A.clauses, c.x = x ∨ c.x' = x

/-- Every auxiliary variable lies in some wide constraint. -/
def AuxUsed : Prop := ∀ y : Fin A.na, ∃ c ∈ A.wide, y ∈ c.ascope

/-- Width of a wide constraint. -/
noncomputable def cwidth (c : WCons A.nX A.na A.adom) : ℝ :=
  c.bscope.card + ∑ y ∈ c.ascope, Real.logb 2 (A.adom y)

/-- Total width `L` of the constraints outside `𝒞_∨`. -/
noncomputable def L : ℝ := (A.wide.map A.cwidth).sum

/-- Largest width `B_w` (`0` if there is none). -/
noncomputable def Bw : ℝ := (A.wide.map A.cwidth).foldr max 0

/-- The value of a wide constraint at a full assignment. -/
def cval (c : WCons A.nX A.na A.adom) (φ : Fin A.nX → Bool) (b : (y : Fin A.na) → Fin (A.adom y)) :
    ℚ :=
  c.f (fun x => φ x) (fun y => b y)

/-- The weight: clauses (as `0/1`) times the wide constraint values. -/
def weight (φ : Fin A.nX → Bool) (b : (y : Fin A.na) → Fin (A.adom y)) : ℚ :=
  (if ∀ c ∈ A.clauses, c.holds φ then 1 else 0) * (A.wide.map fun c => A.cval c φ b).prod

/-- Determined variables outside `X_∨` (def:wide with `X_∨` as integer variables and the
constraints outside `𝒞_∨` as wide constraints). -/
def Determined : Prop :=
  ∀ (φ : Fin A.nX → Bool) (b b' : (y : Fin A.na) → Fin (A.adom y)),
    (∀ c ∈ A.wide, A.cval c φ b ≠ 0) → (∀ c ∈ A.wide, A.cval c φ b' ≠ 0) →
    ∀ y, 2 ≤ (A.wide.filter fun c => decide (y ∈ c.ascope)).length → b y = b' y

/-- `k_i(φ)`. -/
noncomputable def kSel (φ : Fin A.nX → Bool) (i : Fin t) : ℕ :=
  kInd (A.G i) {v | φ (A.var i v) = true}

/-- The component polynomial `Σ_{φ, b} y^{k(φ)} Π_c f_c`. -/
noncomputable def P : MvPolynomial (Fin t) ℚ :=
  ∑ φ : Fin A.nX → Bool, ∑ b : (y : Fin A.na) → Fin (A.adom y),
    MvPolynomial.C (A.weight φ b) * ∏ i, MvPolynomial.X i ^ A.kSel φ i

/-- The component RCSP instance of thm:components with the variables of `X_∨`, no further constraint, the
clauses and the graphs: the order part of the instances of the proof is that of `Comp.inst`. -/
def D0 : ComponentRCSPInstance t := ⟨⟨A.nX, []⟩, A.clauses, A.nv, A.G, A.dec, A.var⟩

/-- A constraint outside `𝒞_∨` as a wide constraint of `Comp.inst A.D0 q`: the same scope (the
variable `x` of `X_∨` is the integer variable `x`, domain `{0,1}`) and the same values. -/
def wideOf {N : ℕ} (h : Comp.base A.D0 ≤ N) (c : WCons A.nX A.na A.adom) :
    WideConstraint N A.na A.adom :=
  ⟨c.bscope.image (Comp.ixX A.D0 h), c.ascope,
    fun a b => c.f (fun x => decide (a ⟨Comp.ixX A.D0 h x.1, Finset.mem_image_of_mem _ x.2⟩ = 1)) b⟩

/-- **The instance `𝓘_q`** of the proof of cor:components-width: the instance `𝓘_q` of
thm:components for `D0` (integer variables `X_∨`, negations, `⊥`, `⊤_i`, colour variables, padding;
the comparisons of the clauses and the edges; the further constraints `1[x ≠ x̄]` and those of the
vertices), the auxiliary variables, and the constraints outside `𝒞_∨` as wide constraints. -/
def inst (q : Fin t → ℕ) : WideInst :=
  ⟨Comp.inst A.D0 q, A.na, A.adom, A.wide.map (A.wideOf (Nat.le_add_right _ _))⟩

end WComponentRCSPInstance

/-- **cor:components-width**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "A clause takes only the values `0` and `1`, so repeated clauses can be removed; then
`|𝒞_∨| ≤ 4|X_∨|²`. Follow the proof of thm:components … The constraints outside `𝒞_∨` become wide
constraints: they keep their scopes and values and need no variable `⊥`. The variables of `X_∨`,
their negations, `⊥`, `⊤_1, …, ⊤_t` and the colour variables are the integer variables, the other
variables of `X` are auxiliary … the order constraints are `|𝒞_∨| + 2m` comparisons and at most
`|X_∨| + n` further constraints on at most `5` variables each. So the parameter `n0 + r` of
thm:tandon-width lies between `S` and `O(S)` … The added integer variables lie in no wide
constraint, so the auxiliary variables are determined. The wide constraints keep total width `L`
and largest width `B_w` … Apply thm:tandon-width to `𝓘_q` for every `q`, and interpolate as in the
proof of thm:components."

Formal: there is `c'` such that for all `t ≥ 1` and data without repeated clauses:
`P = mvInterp n (q ↦ Z(𝓘_q))`; for every grid point `q`, `Z(𝓘_q) = P(q)`, `𝓘_q` is well formed,
keeps determined and used auxiliary variables, its order part is in the class `(5, 1)` with encoding
length `≤ n0^{c'}`, `n0 = 3S + t + 1`, `r = S + 1`, `m0 = |𝒞_∨| + 2m`, and the wide constraints have
total width `L` and largest width `B_w`; there are at most `2^{tℓ(S)}` grid points.

Deviations. (a) As in `ThmComponentsR`: graphs without vertices are kept (hence `t` in `n0`), the
order part has `S` padding variables with domain `{0}` and a constant further constraint on `⊥`
(value `1`, as there is no constraint with empty scope among the order constraints), negations for
all variables of `X_∨`. So `n0 + r = 4S + t + 2` instead of the paper's count; it is still between
`S` and `O(S)` for `t ≤ n` (the paper deletes the empty graphs). (b) Repeated clauses are excluded
by hypothesis (`Nodup`) instead of removed. -/
def CorComponentsWidthR : Prop :=
  ∃ c' : ℕ, ∀ (t : ℕ) (A : WComponentRCSPInstance t), 1 ≤ t → A.clauses.Nodup →
    A.P = mvInterp A.nv (fun q => (A.inst q).Z) ∧
    (∀ q : Fin t → ℕ, (∀ i, 1 ≤ q i ∧ q i ≤ A.nv i + 1) →
      (A.inst q).Z = MvPolynomial.eval (fun i => (q i : ℚ)) A.P ∧
      (A.inst q).WellFormed ∧ (A.Determined → (A.inst q).Determined) ∧
      (A.AuxUsed → ∀ y, ∃ c ∈ (A.inst q).wide, y ∈ c.ascope) ∧
      (A.inst q).ord.InClass 5 1 ∧ (A.inst q).ord.encLen ≤ (A.inst q).ord.n0 ^ c' ∧
      (A.inst q).ord.n0 = 3 * A.S + t + 1 ∧ (A.inst q).ord.r = A.S + 1 ∧
      (A.inst q).ord.m0 = A.clauses.length + 2 * A.m ∧
      (A.inst q).totalWidth = A.L ∧ TW.Bw (A.inst q) = A.Bw) ∧
    ((∏ i, (A.nv i + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (t * ell A.S)

/-- The finitary data that a description of cor:components-width lists: `t`, `|X_∨|`, the domain
sizes of the other variables, the clauses, the graphs (vertex numbers, edges, vertex variables), and
for every constraint outside `𝒞_∨` its scope (Boolean and auxiliary variables) and `q_c`. -/
abbrev CompSkel :=
  ℕ × ℕ × List ℕ × List (ℕ × Bool × ℕ × Bool) × List (ℕ × List (ℕ × ℕ) × List ℕ) ×
    List (List ℕ × List ℕ × ℕ)

/-- The skeleton of a component RCSP instance with the integers `q_c`. -/
noncomputable def compSkel {t : ℕ} (A : WComponentRCSPInstance t) (q : Fin A.wide.length → ℕ) : CompSkel :=
  (t, A.nX, List.ofFn A.adom, A.clauses.map fun c => ((c.x : ℕ), c.p, (c.x' : ℕ), c.p'),
    List.ofFn (fun i => (A.nv i, (haveI := A.dec i; edgeList (A.G i)).map fun e => ((e.1 : ℕ), (e.2 : ℕ)),
      List.ofFn fun v => (A.var i v : ℕ))),
    List.ofFn fun i => (((A.wide.get i).bscope.sort (· ≤ ·)).map Fin.val,
      ((A.wide.get i).ascope.sort (· ≤ ·)).map Fin.val, q i))

/-- Descriptions (binary words) of data of cor:components-width ("given as in thm:tandon-width"),
with the integers `q_c`. -/
structure WCompDescs where
  /-- The descriptions in the family. -/
  dom : Set Word
  /-- The number of graphs. -/
  t : Word → ℕ
  /-- The described data. -/
  data : (x : Word) → WComponentRCSPInstance (t x)
  /-- The integers `q_c`. -/
  q : (x : Word) → Fin (data x).wide.length → ℕ

namespace WCompDescs

variable (D : WCompDescs)

/-- The hypotheses on the wide constraints of every description, for the polynomial bound
`bd x ^ c`: determined and used auxiliary variables, description length and number of wide
constraints at most `bd^c`, and every `q_c ≥ 1` of at most `bd^c` bits with `q_c f_c`
integer-valued. -/
def ValidW (bd : Word → ℝ) (c : ℕ) : Prop :=
  ∀ x ∈ D.dom, (D.data x).Determined ∧ (D.data x).AuxUsed ∧ (x.length : ℝ) ≤ bd x ^ c ∧
    ((D.data x).wide.length : ℝ) ≤ bd x ^ c ∧
    ∀ i : Fin (D.data x).wide.length, 1 ≤ D.q x i ∧ (Nat.size (D.q x i) : ℝ) ≤ bd x ^ c ∧
      ∀ a b, ∃ z : ℤ, (D.q x i : ℚ) * ((D.data x).wide.get i).f a b = z

/-- `S + L + 1`. -/
noncomputable def par (x : Word) : ℝ := ((D.data x).S : ℝ) + (D.data x).L + 1

/-- The hypotheses of cor:components-width: `t ≥ 1`, the Boolean variables are exactly `X_∨`, and
`ValidW` with the bound `(S + L + 1)^c`. -/
def Valid (c : ℕ) : Prop :=
  (∀ x ∈ D.dom, 1 ≤ D.t x ∧ (D.data x).XVeeExact) ∧ D.ValidW D.par c

/-- Computing the skeleton from the description. -/
noncomputable def skelProblem : Problem := descProblem fun x => compSkel (D.data x) (D.q x)

/-- Evaluating `q_c f_c` from the description. -/
def evalProblem : Problem where
  Inp := Σ x : Word, Σ i : Fin (D.data x).wide.length,
    (↥((D.data x).wide.get i).bscope → Bool) ×
      ((y : ↥((D.data x).wide.get i).ascope) → Fin ((D.data x).adom y))
  Out := ℚ
  spec e := (D.q e.1 e.2.1 : ℚ) * ((D.data e.1).wide.get e.2.1).f e.2.2.1 e.2.2.2
  size e := e.1.length + Nat.size e.2.1

/-- Computing the component polynomial (coefficient list) from the description. -/
noncomputable def polyProblem : Problem :=
  descProblem fun x => mvCoeffList (fun i => (D.data x).nv i + 1) (D.data x).P

end WCompDescs

end CW

open CW in
/-- **cor:components-width** (component polynomial with wide constraints). Tier **T** (stated, not to
be proved in this model). **Depends on `thm:tandon-width`** (`ThmTandonWidthT`, taken as a
hypothesis); does not depend on `TandonHyp`.

Paper: "Let `t ≥ 1`. Let `𝓘` be an instance of Ring CSP over `ℚ` with a set `X` of variables, in which
the constraints of a set `𝒞_∨ ⊆ 𝒞` are clauses on Boolean variables. Let the graphs `G_i`, the
numbers `n` and `m` and the variables `x^i_v`, now Boolean variables in `X`, be as in thm:components.
Let `X_∨` consist of the variables `x^i_v` and the variables of the clauses, and let
`S = n + |X_∨|`. Let the variables outside `X_∨` be determined as in def:wide, with the variables of
`X_∨` as integer variables and the constraints outside `𝒞_∨` as wide constraints, and let these
constraints have total width `L` and largest width `B_w` and be given as in thm:tandon-width, with
`(S+L)^{O(1)}` in place of `(n0+L)^{O(1)}`. Then the component polynomial of thm:components can be
computed in space `(S+L)^{O(1)}`, in time `2^{O(E_w+tℓ(S))}` and in time
`2^{O(E'_w(S+|𝒞_∨|+m)+tℓ(S))}`. If `B_w ≤ (S+L)^{1-ε}` for a fixed `ε > 0`, these times are
`2^{O(τ̂(S)+L/√log(2+L)+tℓ(S))}` and `2^{O(τ(S+|𝒞_∨|+m)+L/√log(2+L)+tℓ(S))}`."

Formal: `ThmTandonWidthT M →` for every exponent `c` and constant `K'`, a constant `K` such that every
family of valid descriptions (`WCompDescs.Valid c`) whose skeleton and values `q_c f_c` are
computable in time `K'(S+L+1)^c` has both bounds; and for every `ε > 0` a constant with the two
bounds of the last sentence on the families with `B_w ≤ (S+L)^{1-ε}`.

Deviations. (a) Space out of scope. (b) Descriptions as in `ThmTandonWidthT` (words, skeleton,
evaluator; finite inputs, DESIGN.md §2.3). (c) The Boolean variables of the data are exactly `X_∨`;
the other variables of `X` are the auxiliary variables (a Boolean variable outside `X_∨` is an
auxiliary variable with domain size `2`), and auxiliary variables in no wide constraint are excluded
(as in `ThmTandonWidthT` (e)). (d) `|𝒞_∨|` is the length of the clause list (repetitions counted,
which only weakens the second bound). -/
def CorComponentsWidth (M : TimeModel) : Prop :=
  ThmTandonWidthT M → ∀ c : ℕ, ∀ K' : ℝ,
    (∃ K : ℝ, 0 < K ∧ ∀ D : WCompDescs, D.Valid c →
      M.Within D.skelProblem D.dom (fun x => K' * D.par x ^ c) →
      M.Within D.evalProblem {e | e.1 ∈ D.dom} (fun e => K' * D.par e.1 ^ c) →
      M.Within D.polyProblem D.dom (fun x => (2 : ℝ) ^ (K * (EWr (D.data x).S (D.data x).L
          (D.data x).Bw + D.t x * ell (D.data x).S + 1))) ∧
        M.Within D.polyProblem D.dom (fun x => (2 : ℝ) ^ (K * (EW'r ((D.data x).S +
          (D.data x).clauses.length + (D.data x).m) (D.data x).S (D.data x).L (D.data x).Bw +
            D.t x * ell (D.data x).S + 1)))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ D : WCompDescs, D.Valid c →
      (∀ x ∈ D.dom, (D.data x).Bw ≤ (((D.data x).S : ℝ) + (D.data x).L) ^ (1 - ε)) →
      M.Within D.skelProblem D.dom (fun x => K' * D.par x ^ c) →
      M.Within D.evalProblem {e | e.1 ∈ D.dom} (fun e => K' * D.par e.1 ^ c) →
      M.Within D.polyProblem D.dom (fun x => (2 : ℝ) ^ (K * (tauHat (D.data x).S +
          (D.data x).L / Real.sqrt (Real.logb 2 (2 + (D.data x).L)) + D.t x * ell (D.data x).S + 1))) ∧
        M.Within D.polyProblem D.dom (fun x => (2 : ℝ) ^ (K * (tau ((D.data x).S +
          (D.data x).clauses.length + (D.data x).m) +
          (D.data x).L / Real.sqrt (Real.logb 2 (2 + (D.data x).L)) + D.t x * ell (D.data x).S + 1)))

/-! ## §4 cor:directed-width -/

namespace DW

open CW

/-- The data of cor:directed-width: data of cor:components-width (`t ≥ 0`), a directed graph `H` on
`Fin nH` (loops allowed, no parallel arcs), a variable `x_v` of `X_∨` for every vertex of `H`, a
vertex `r` and sets `W, T` (as in `Batch2.DirData`). -/
structure WDirData (t : ℕ) where
  /-- The data of cor:components-width. -/
  C : WComponentRCSPInstance t
  /-- Number of vertices of `H`. -/
  nH : ℕ
  /-- The directed graph. -/
  H : Digraph (Fin nH)
  /-- Decidable adjacency. -/
  decH : DecidableRel H.Adj
  /-- The variable of each vertex of `H`. -/
  xv : Fin nH → Fin C.nX
  /-- The root of (iv). -/
  r : Fin nH
  /-- The set `W` of (v). -/
  W : Finset (Fin nH)
  /-- The set `T` of (v). -/
  T : Finset (Fin nH)

namespace WDirData

variable {t : ℕ} (A : WDirData t)

/-- The data of thm:directed with the component RCSP instance `D0` (no further constraint); its `S` is
`|X_∨| + n + n_H`. -/
def toDir : DirData t := ⟨A.C.D0, A.nH, A.H, A.decH, A.xv, A.r, A.W, A.T⟩

/-- `S = n + n_H + |X_∨|`. -/
def S : ℕ := A.C.n + A.nH + A.C.nX

/-- The Boolean variables are exactly `X_∨` (vertex variables of the `G_i` and of `H`, and clause
variables). -/
def XVeeExact : Prop :=
  ∀ x : Fin A.C.nX, (∃ i v, A.C.var i v = x) ∨ (∃ v, A.xv v = x) ∨
    ∃ c ∈ A.C.clauses, c.x = x ∨ c.x' = x

open Classical in
/-- `P_Π = Σ_{φ, b} 1[D_φ has Π] y^{k(φ)} Π_c f_c`. -/
noncomputable def PPi (pr : DirProp) : MvPolynomial (Fin t) ℚ :=
  ∑ φ : Fin A.C.nX → Bool, ∑ b : (y : Fin A.C.na) → Fin (A.C.adom y),
    MvPolynomial.C (if A.toDir.holds pr (A.toDir.sel φ) then A.C.weight φ b else 0) *
      ∏ i, MvPolynomial.X i ^ A.C.kSel φ i

/-- **The instances** of the proof of cor:directed-width: those of thm:directed for `toDir`
(`Dir.inst`), with the auxiliary variables and the constraints outside `𝒞_∨` as wide constraints. -/
def inst (pr : DirProp) (q : Fin t → ℕ) (p qq : ℕ) : WideInst :=
  ⟨Dir.inst A.toDir pr q p qq, A.C.na, A.C.adom,
    A.C.wide.map (A.C.wideOf (Dir.base_le A.toDir (Nat.le_add_right _ _)))⟩

end WDirData

end DW

open CW DW in
/-- **cor:directed-width**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "Follow the proof of thm:directed … with the changes of the proof of
cor:components-width, including the removal of repeated clauses … The order constraints are at most
`|𝒞_∨| + n_H + 2m + 3m_H` comparisons and at most `|X_∨| + n + n_H` further constraints … on at most
`8` variables each. … the parameter `n0 + r` of thm:tandon-width lies between `S` and `O(S)`, the
order constraints have a binary encoding of length `n0^{O(1)}` …, the auxiliary variables are
determined, the wide constraints keep total width `L` and largest width `B_w` … The interpolation
at the end of the proof of thm:directed, one coefficient at a time from the values at the at most
`(S+1)^{t+2}` grid points, gives the space and the term `tℓ(S)`."

Formal: there is `c'` such that for all `t`, data without repeated clauses and every property `Π`:
`P_Π = Dir.post Π (Z ∘ inst Π)`; for every grid point the instance is well formed, keeps determined
and used auxiliary variables, its order part is in the class `(8, 1)` with encoding length
`≤ n0^{c'}`, `n0 = base + 4n_H + 3 + S`, `m0 ≤ |𝒞_∨| + n_H + 2m + 3m_H`, `r ≤ S + 1`, and the wide
constraints have total width `L` and largest width `B_w`; there are at most `2^{(t+2)ℓ(S)}` grid
points.

Deviations: those of `ThmDirectedR` and of `CorComponentsWidthR`. -/
def CorDirectedWidthR : Prop :=
  ∃ c' : ℕ, ∀ (t : ℕ) (A : WDirData t), A.C.clauses.Nodup → ∀ pr : DirProp,
    A.PPi pr = Dir.post A.toDir pr (fun q p qq => (A.inst pr q p qq).Z) ∧
    (∀ (q : Fin t → ℕ) (p qq : ℕ), (∀ i, 1 ≤ q i ∧ q i ≤ A.C.nv i + 1) → p ≤ A.nH →
      qq ≤ A.nH + 2 →
      (A.inst pr q p qq).WellFormed ∧ (A.C.Determined → (A.inst pr q p qq).Determined) ∧
      (A.C.AuxUsed → ∀ y, ∃ c ∈ (A.inst pr q p qq).wide, y ∈ c.ascope) ∧
      (A.inst pr q p qq).ord.InClass 8 1 ∧
      (A.inst pr q p qq).ord.encLen ≤ (A.inst pr q p qq).ord.n0 ^ c' ∧
      (A.inst pr q p qq).ord.n0 = Comp.base A.toDir.D + (4 * A.nH + 3) + A.S ∧
      (A.inst pr q p qq).ord.m0 ≤ A.C.clauses.length + A.nH + 2 * A.C.m + 3 * A.toDir.mH ∧
      (A.inst pr q p qq).ord.r ≤ A.S + 1 ∧
      (A.inst pr q p qq).totalWidth = A.C.L ∧ TW.Bw (A.inst pr q p qq) = A.C.Bw) ∧
    ((∏ i, (A.C.nv i + 1) : ℕ) * ((A.nH + 1) ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((t + 2) * ell A.S)

namespace DW

open CW

/-- Descriptions of data of cor:directed-width, with the integers `q_c`. -/
structure WDirDescs where
  /-- The descriptions in the family. -/
  dom : Set Word
  /-- The number of graphs `G_i`. -/
  t : Word → ℕ
  /-- The described data. -/
  data : (x : Word) → WDirData (t x)
  /-- The integers `q_c`. -/
  q : (x : Word) → Fin (data x).C.wide.length → ℕ

namespace WDirDescs

variable (D : WDirDescs)

/-- The component part, as descriptions of cor:components-width. -/
def comp : WCompDescs := ⟨D.dom, D.t, fun x => (D.data x).C, D.q⟩

/-- `S + L + 1`. -/
noncomputable def par (x : Word) : ℝ := ((D.data x).S : ℝ) + (D.data x).C.L + 1

/-- The hypotheses of cor:directed-width: the Boolean variables are exactly `X_∨`, and `ValidW` with
the bound `(S + L + 1)^c`. -/
def Valid (c : ℕ) : Prop := (∀ x ∈ D.dom, (D.data x).XVeeExact) ∧ D.comp.ValidW D.par c

/-- The skeleton: that of the component part, and `H` (arcs), the `x_v`, `r`, `W`, `T`. -/
noncomputable def skelProblem : Problem :=
  descProblem fun x => (compSkel (D.data x).C (D.q x), (D.data x).nH,
    (haveI := (D.data x).decH; arcList (D.data x).H).map (fun e => ((e.1 : ℕ), (e.2 : ℕ))),
    List.ofFn (fun v => ((D.data x).xv v : ℕ)), ((D.data x).r : ℕ),
    ((D.data x).W.sort (· ≤ ·)).map Fin.val, ((D.data x).T.sort (· ≤ ·)).map Fin.val)

/-- Computing `P_Π` (coefficient list) from the description. -/
noncomputable def polyProblem (pr : DirProp) : Problem :=
  descProblem fun x => mvCoeffList (fun i => (D.data x).C.nv i + 1) ((D.data x).PPi pr)

end WDirDescs

end DW

open CW DW in
/-- **cor:directed-width** (selected directed subgraphs with wide constraints). Tier **T** (stated,
not to be proved in this model). **Depends on `thm:tandon-width`** (`ThmTandonWidthT`, taken as a
hypothesis); does not depend on `TandonHyp`.

Paper: "Let `t ≥ 0`. Let `𝓘`, `X`, `𝒞_∨`, the graphs `G_1, …, G_t`, the variables `x^i_v`, now
Boolean variables in `X`, and the numbers `n = n_1 + ⋯ + n_t` and `m = m_1 + ⋯ + m_t` be as in
cor:components-width, and let `H`, `n_H`, `m_H`, `r`, `W`, `T`, the variables `x_v`, now Boolean
variables in `X`, and the polynomials `P_Π` be as in thm:directed. Let `X_∨` consist of the
variables `x^i_v`, the variables `x_v` and the variables of the clauses, and let
`S = n + n_H + |X_∨|`. Let the variables outside `X_∨` be determined, and let the constraints
outside `𝒞_∨` have total width `L` and largest width `B_w` and be given, as in cor:components-width.
Then, for each property `Π` of thm:directed (i) to (v), the polynomial `P_Π` can be computed in space
`(S+L)^{O(1)}`, in time `2^{O(E_w+tℓ(S))}` and in time `2^{O(E'_w(S+|𝒞_∨|+m+m_H)+tℓ(S))}`. If
`B_w ≤ (S+L)^{1-ε}` for a fixed `ε > 0`, these times are `2^{O(τ̂(S)+L/√log(2+L)+tℓ(S))}` and
`2^{O(τ(S+|𝒞_∨|+m+m_H)+L/√log(2+L)+tℓ(S))}`."

Formal: as `CorComponentsWidth`, for every property `Π`, with `WDirDescs`.

Deviations: as in `CorComponentsWidth`. -/
def CorDirectedWidth (M : TimeModel) : Prop :=
  ThmTandonWidthT M → ∀ (pr : DirProp) (c : ℕ) (K' : ℝ),
    (∃ K : ℝ, 0 < K ∧ ∀ D : WDirDescs, D.Valid c →
      M.Within D.skelProblem D.dom (fun x => K' * D.par x ^ c) →
      M.Within D.comp.evalProblem {e | e.1 ∈ D.dom} (fun e => K' * D.par e.1 ^ c) →
      M.Within (D.polyProblem pr) D.dom (fun x => (2 : ℝ) ^ (K * (EWr (D.data x).S
          (D.data x).C.L (D.data x).C.Bw + D.t x * ell (D.data x).S + 1))) ∧
        M.Within (D.polyProblem pr) D.dom (fun x => (2 : ℝ) ^ (K * (EW'r ((D.data x).S +
          (D.data x).C.clauses.length + (D.data x).C.m + (D.data x).toDir.mH) (D.data x).S
            (D.data x).C.L (D.data x).C.Bw + D.t x * ell (D.data x).S + 1)))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ D : WDirDescs, D.Valid c →
      (∀ x ∈ D.dom, (D.data x).C.Bw ≤ (((D.data x).S : ℝ) + (D.data x).C.L) ^ (1 - ε)) →
      M.Within D.skelProblem D.dom (fun x => K' * D.par x ^ c) →
      M.Within D.comp.evalProblem {e | e.1 ∈ D.dom} (fun e => K' * D.par e.1 ^ c) →
      M.Within (D.polyProblem pr) D.dom (fun x => (2 : ℝ) ^ (K * (tauHat (D.data x).S +
          (D.data x).C.L / Real.sqrt (Real.logb 2 (2 + (D.data x).C.L)) +
            D.t x * ell (D.data x).S + 1))) ∧
        M.Within (D.polyProblem pr) D.dom (fun x => (2 : ℝ) ^ (K * (tau ((D.data x).S +
          (D.data x).C.clauses.length + (D.data x).C.m + (D.data x).toDir.mH) +
          (D.data x).C.L / Real.sqrt (Real.logb 2 (2 + (D.data x).C.L)) +
            D.t x * ell (D.data x).S + 1)))

/-! ## §5 lem:vertex-encoding (iii) -/

namespace VE3

open CW

/-- Lift a wide constraint to `nX + k` Boolean variables (the first `nX` are the old ones). -/
def liftWC {nX na : ℕ} {adom : Fin na → ℕ} (k : ℕ) (c : WCons nX na adom) :
    WCons (nX + k) na adom :=
  ⟨c.bscope.map (Fin.castAddEmb k), c.ascope,
    fun b bb => c.f (fun x => b ⟨Fin.castAdd k x.1, Finset.mem_map_of_mem _ x.2⟩) bb⟩

variable {t : ℕ} (A : WVEData t)

/-- The data of (iii) without the vertex-encoding part, as data of cor:components-width. -/
def comp : WComponentRCSPInstance t := ⟨A.nX, A.na, A.adom, A.wide, A.clauses, A.nv, A.G, A.dec, A.var⟩

/-- **The instance `𝓘'[j, j']`** of the proof of (iii): `𝓘` with, for every `F ∈ 𝓕`, a Boolean variable
`x'_F` (index `|X_∨| + f` for the `f`-th set), a constraint on `x'_F` with value `-1` at `1` and `1` at
`0`, and for every `u ∈ F` the clause `¬x'_F ∨ ¬x_u` (`θ = 1`) or `¬x'_F ∨ x_u` (`θ = 0`); and
(lem:size-cost with `W = {x_v}`, `θ_{x_v} = θ`, the costs `κ_v`) for every `v ∈ V` the constraint on
`x_v` with value `j j'^{κ_v}` at `θ` and `1` otherwise. The new constraints on one variable are
constraints outside `𝒞_∨` (wide constraints of width `1`). -/
def scW (j j' : ℕ) : WComponentRCSPInstance t where
  nX := A.nX + A.F.length
  na := A.na
  adom := A.adom
  wide := A.wide.map (liftWC A.F.length) ++
    (List.finRange A.F.length).map (fun f =>
      ⟨{Fin.natAdd A.nX f}, ∅, fun b _ => if b ⟨_, Finset.mem_singleton_self _⟩ then -1 else 1⟩) ++
    (List.finRange A.nV).map fun v =>
      ⟨{Fin.castAdd A.F.length (A.xV v)}, ∅, fun b _ =>
        if b ⟨_, Finset.mem_singleton_self _⟩ = A.θ then (j : ℚ) * (j' : ℚ) ^ A.κ v else 1⟩
  clauses := A.clauses.map (liftCl A.F.length) ++
    (List.finRange A.F.length).flatMap fun f =>
      ((List.finRange A.nV).filter fun u => u ∈ A.F.get f).map fun u =>
        ⟨Fin.natAdd A.nX f, false, Fin.castAdd A.F.length (A.xV u), !A.θ⟩
  nv := A.nv
  G := A.G
  dec := A.dec
  var := fun i v => Fin.castAdd A.F.length (A.var i v)

/-- Descriptions of data of (iii), with the integers `q_c`. -/
structure WVEDescs where
  /-- The descriptions in the family. -/
  dom : Set Word
  /-- The number of graphs. -/
  t : Word → ℕ
  /-- The described data. -/
  data : (x : Word) → WVEData (t x)
  /-- The integers `q_c`. -/
  q : (x : Word) → Fin (data x).wide.length → ℕ

namespace WVEDescs

variable (D : WVEDescs)

/-- The component part, as descriptions of cor:components-width. -/
def toComp : WCompDescs := ⟨D.dom, D.t, fun x => comp (D.data x), D.q⟩

/-- `S + L + 1` with the `S = n + |X_∨| + |𝓕|` of (iii). -/
noncomputable def par (x : Word) : ℝ := ((D.data x).S : ℝ) + (D.data x).L + 1

/-- The hypotheses of (iii) for fixed `C` and `c`: `t ≥ 1`, the Boolean variables are exactly `X_∨`,
the `x_v` are distinct, `κ_v ≤ S^C`, and `ValidW` with the bound `(S + L + 1)^c`. -/
def Valid (C c : ℕ) : Prop :=
  (∀ x ∈ D.dom, 1 ≤ D.t x ∧ (D.data x).XVeeExact ∧ Function.Injective (D.data x).xV ∧
    ∀ v, (D.data x).κ v ≤ (D.data x).S ^ C) ∧ D.toComp.ValidW D.par c

/-- The skeleton: that of the component part, and `V` (the `x_v`), `θ`, `𝓕`, `κ`. -/
noncomputable def skelProblem : Problem :=
  descProblem fun x => (compSkel (comp (D.data x)) (D.q x), (D.data x).nV,
    List.ofFn (fun v => ((D.data x).xV v : ℕ)), (D.data x).θ,
    (D.data x).F.map (fun F => (F.sort (· ≤ ·)).map Fin.val), List.ofFn (D.data x).κ)

/-- The problem of (iii) on descriptions: given the description and `(s, h, a)` (in binary; `a` as a
list of length `t`), output `Φ_𝓘(s, h, a)`. -/
noncomputable def phiProblem : Problem where
  Inp := Word × ℤ × ℤ × List ℤ
  Out := ℚ
  spec e := (D.data e.1).Phi e.2.1 e.2.2.1 (fun i => e.2.2.2.getD i 0)
  size e := e.1.length + intBits e.2.1 + intBits e.2.2.1 + (e.2.2.2.map intBits).sum

/-- The inputs for fixed `C`: a description of the family, `a` of length `t`, and the index in the
range where `Φ` can be nonzero (as in `VEWide.wveFamily`). -/
def family (C : ℕ) : Set (Word × ℤ × ℤ × List ℤ) :=
  {e | e.1 ∈ D.dom ∧ e.2.2.2.length = D.t e.1 ∧ 0 ≤ e.2.1 ∧ e.2.1 ≤ (D.data e.1).nV ∧
    0 ≤ e.2.2.1 ∧ e.2.2.1 ≤ ((D.data e.1).nV : ℤ) * ((D.data e.1).S : ℤ) ^ C ∧
    ∀ i : Fin (D.t e.1), 0 ≤ e.2.2.2.getD i 0 ∧ e.2.2.2.getD i 0 ≤ (D.data e.1).nv i}


end WVEDescs

end VE3

open CW VE3 in
/-- **lem:vertex-encoding (iii)**, reduction. Tier **R**. Does not depend on `TandonHyp`.

Paper's proof: "In (iii), we may assume `∅ ∉ 𝓕`, as otherwise every `Φ_𝓘(s,h,a)` is `0`. Then `𝓘'` is
as in cor:components-width with `x'_F ∈ X_∨`, so that its number `n + |X_∨|` is `S`, and with the
constraints on the variables `x'_F`, of width `1` and values `±1`, as further constraints; these keep
the variables outside `X_∨` determined and make the largest width `max{B_w, 1}`. Its total width is
`L + |𝓕|`, and `|𝓕| ≤ S`, so `ℓ_w(S, L+|𝓕|, max{B_w,1}) ≥ ℓ_w(S, L, B_w)` and the numerators of
`E_w` and `E'_w(S')` grow by at most `S`. As `W ⊆ X_∨`, the text after lem:size-cost gives (iii)"
(with, from the proof of (i), `Ψ_{s,h} = Σ_a Φ_𝓘(s,h,a) y^a` for lem:size-cost with `W = {x_v}`,
`θ_{x_v} = θ`, `κ_v`, `N = S ≥ |V|`, `μ(φ) = y^{k(φ)}`, and the instances `𝓘'[j, j']` whose total
width is at most `N` larger).

Formal: for fixed `C ≥ 1`, data of (iii) with distinct `x_v` and `κ_v ≤ S^C`, and all integers
`s, h`: `Σ_{a ≤ n} Φ(s,h,a) y^a = Σ_{j ∈ [S+1]} Σ_{j' ∈ [S^{C+1}+1]} γ^{s,h}_{j,j'} P(𝓘'[j,j'])`; every
`𝓘'[j,j']` has `S(𝓘'[j,j']) = S` (the `S = n + |X_∨|` of cor:components-width, here
`n + |X_∨| + |𝓕|`), total width at most `L + 2S`, largest width at most `max{B_w, 1}`,
`|𝒞_∨| + Σ_F |F|` clauses, the same `m` (so its `S + |𝒞_∨| + m` is the `S'` of (iii)), keeps
determined and used auxiliary variables, and its Boolean variables are exactly its `X_∨` if those of
`𝓘` are and `∅ ∉ 𝓕`.

Deviations. (a) `𝓘'` and the instances `𝓘'[j,j']` of lem:size-cost are one construction (`scW`), as in
`Batch2.LemVertexEncodingR`; its total width bound `L + 2S` contains `|𝓕| + |V| ≤ 2S`. -/
def LemVertexEncodingIIIR : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ (t : ℕ) (A : WVEData t), Function.Injective A.xV →
    (∀ v, A.κ v ≤ A.S ^ C) →
    (∀ s h : ℤ,
      ∑ a ∈ Fintype.piFinset (fun i => Finset.range (A.nv i + 1)),
          MvPolynomial.C (A.Phi s h (fun i => (a i : ℤ))) * ∏ i, MvPolynomial.X i ^ a i =
        ∑ j ∈ Finset.Icc 1 (A.S + 1), ∑ j' ∈ Finset.Icc 1 (A.S ^ (C + 1) + 1),
          MvPolynomial.C (gamma A.S C s h j j') * (scW A j j').P) ∧
    ∀ j j' : ℕ, (scW A j j').S = A.S ∧ (scW A j j').L ≤ A.L + 2 * A.S ∧
      (scW A j j').Bw ≤ max A.Bw 1 ∧
      (scW A j j').clauses.length = A.clauses.length + (A.F.map Finset.card).sum ∧
      (scW A j j').m = A.m ∧ (A.Determined → (scW A j j').Determined) ∧
      (A.AuxUsed → (scW A j j').AuxUsed) ∧ (A.XVeeExact → ∅ ∉ A.F → (scW A j j').XVeeExact)

open VE3 in
/-- **lem:vertex-encoding (iii)** in full (wide constraints given by descriptions, as in
thm:tandon-width). Tier **T** (stated, not to be proved in this model). A named proposition like
`VEWide.LemVertexEncodingIIIT`; does not depend on `TandonHyp`; its proof goes through
cor:components-width (`LemVertexEncodingIIIFromWidth`).

Paper: "(iii) Suppose instead that `𝓘`, `X_∨` and `L` are as in cor:components-width, with largest
width `B_w` of the constraints outside `𝒞_∨`, that `x_v ∈ X_∨` for every `v ∈ V`, and let
`S = n + |X_∨| + |𝓕|`. With the exponents `E_w` and `E'_w` of sec:wide for these `S`, `L` and `B_w`,
every `Φ_𝓘(s,h,a)` can be computed in space `(S+L)^{O(1)}`, in time `2^{O(E_w+tℓ(S))}` and in time
`2^{O(E'_w(S')+tℓ(S))}`" (`κ_v ∈ {0, …, S^C}`, `C` fixed, `S' = S + |𝒞_∨| + Σ_{F∈𝓕} |F| + m`).

Formal: for fixed `C ≥ 1`, exponent `c` and constant `K'`, a constant `K` such that every family of
valid descriptions (`WVEDescs.Valid C c`) whose skeleton and values `q_c f_c` are computable in time
`K'(S+L+1)^c` has both bounds on its inputs `(x, s, h, a)` (`WVEDescs.family`).

Deviations. (a) Space out of scope. (b) Descriptions as in `CorComponentsWidth`. (c) The index is
restricted to the range where `Φ` can be nonzero, as in `VEWide.LemVertexEncodingIIIT`. -/
def LemVertexEncodingIIIFull (M : TimeModel) : Prop :=
  ∀ C c : ℕ, 1 ≤ C → ∀ K' : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ D : WVEDescs, D.Valid C c →
    M.Within D.skelProblem D.dom (fun x => K' * D.par x ^ c) →
    M.Within D.toComp.evalProblem {e | e.1 ∈ D.dom} (fun e => K' * D.par e.1 ^ c) →
    M.Within D.phiProblem (D.family C) (fun e => (2 : ℝ) ^ (K * (EWr (D.data e.1).S
        (D.data e.1).L (D.data e.1).Bw + D.t e.1 * ell (D.data e.1).S + 1))) ∧
      M.Within D.phiProblem (D.family C) (fun e => (2 : ℝ) ^ (K * (EW'r (D.data e.1).S'
        (D.data e.1).S (D.data e.1).L (D.data e.1).Bw + D.t e.1 * ell (D.data e.1).S + 1)))

/-- **Link (b)**: the full (iii) implies the approved table form `VEWide.LemVertexEncodingIIIT` used by
batch 3. Tier **T**: a family of table-given data is turned into descriptions (the table of a wide
constraint is a description from which `q_c`, a common denominator, and the values are computed in
polynomial time), which needs closure laws of a machine model; not provable for an abstract
`TimeModel`. A function of the model, to be proved for a concrete machine model. -/
def LemVertexEncodingIIIFullImpliesT (M : TimeModel) : Prop :=
  LemVertexEncodingIIIFull M → LemVertexEncodingIIIT M

/-- **(iii) from thm:tandon-width**: the proof of (iii) (`LemVertexEncodingIIIR`, lem:size-cost and
cor:components-width) in the time model. Tier **T** (needs a machine model). A function of the
model, to be proved for a concrete machine model. -/
def LemVertexEncodingIIIFromWidth (M : TimeModel) : Prop :=
  ThmTandonWidthT M → CorComponentsWidth M → LemSizeCostGammaTime M →
    LemVertexEncodingIIIFull M

end PaperII.Batch5
