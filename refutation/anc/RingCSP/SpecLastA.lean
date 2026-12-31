module

public import RingCSP.Rcsp.SqrtDefs

/-!
# `RingCSPSpecLastA`: `lem:sqrt-params`, `lem:amplify-pieces` and `lem:general` with the paper's constants

Statements only (no proofs); the proofs live in `RingCSP/LastA/`.

## Model

Everything is stated in the operation-count model that the Lean development uses for
`thm:rcsp-sqrt` and `def:achievable`: a *straight-line program* over an abstract oracle type
(`RingCSP.Rcsp.OInstr`, `OComputes`, `OCost` in `RingCSP/Rcsp/Oracle.lean`), whose value
(`OVal`) is defined uniformly over **every commutative ring** and every answer vector of the
oracles, one oracle per constraint and assignment to its scope. `OCost v T` says that `v` has such
a program of length at most `T`; the length is the number of operations. `ZNF K d` is the
partition function of the normal-form instance with `K` constraints in which the edge `{a,b}` has
domain `Fin (d s(a,b))`; `specZ S` is the partition function of a `RingCSPSpec.Shape`.

As in `RingCSP.Rcsp.Achievable` (the Lean form of `def:achievable`), a `(K, λ)`-instance in normal
form is modelled by arbitrary edge domain sizes `1 ≤ d E ≤ 2^λ` rather than domains
`{0,1}^λ`; this is equivalent and avoids the embedding of `sec:normal`.

## What the paper says, what is stated here, deviations

* `def:achievable` (with a factor `M`). Paper: an algorithm *achieves `e` for `K` with factor `M`*
  if it computes the partition function of every `(K, λ)`-instance in normal form, for every
  integer `λ ≥ 1`, with at most `2^{eK²λ} M(λ)` operations. Stated as `AchievableF K e M`
  (`M : ℕ → ℝ`, the paper's `M : {1,2,…} → [1,∞)`), and `AchievableFUpTo K e M Λ` for the
  restriction to `λ ≤ Λ` (used to state the paper's clause "it calls `𝓑` on `(K,λ)`-instances with
  `λ ≤ L + 5K³B`"). `AchievableFConst` records that for a constant `M` this is literally the
  development's `RingCSP.Rcsp.Achievable`. Deviation: non-uniform, as everywhere in Part A — for
  each `λ` and each family of domain sizes a program exists; the paper's single algorithm is Part B
  (`RingCSP/Alg`, `RingCSP/Unif`). `M_J(λ) = (J(λ+1))^{Ĉ J²}` of the paper is `Mfac Ĉ J λ`.
  `AchievableFConst` holds *up to commutativity*: `AchievableF` bounds by `⌊2^{eK²λ}κ⌋`,
  `Achievable` by `⌊κ 2^{eK²λ}⌋`. `M : ℕ → ℝ` is also constrained at `n = 0` (`1 ≤ M 0`,
  monotone from `0`), where the paper's `M` is undefined; this is harmless, since every statement
  uses `M` only at arguments `≥ 1` and the paper's `M` extends by `M 0 := M 1`. `AchievableF` and
  `Mfac` are defined for every `K` and `J` (including `0`); the lemmas carry the paper's
  restrictions where they need them.

* `eq:sqrt-params`. The numbers `K̂_j, ĝ_j, ζ_j, λ_{0,j}, q_j, ê_j`. `K̂_j`, `ĝ_j` and `ζ_j` are
  the development's `RingCSP.Rcsp.Khat`, `ghat`, `zeta` (identical to the paper's), `λ_{0,j}` is
  `lam0P` (`= RingCSP.UnifSeg.lam0`, by `rfl`), and `q_j` and `ê_j` are `qP` and `ehatP`, defined
  here with **the paper's constants**: `q_j = c₀ log₂(2λ_{0,j}) / (4 λ_{0,j})` and
  `ê_{j+1} = (1/√2 + 3ζ_j + q_j) ê_j + q_j + 3/K̂_j`. `EqSqrtParams` records the display; it
  is definitional (every conjunct holds by unfolding), a check that the definitions are the
  paper's, not a mathematical statement.
  (The development has `RingCSP.Rcsp.ehat` with `8ζ_j` and `4/K̂_j` and no `q_j`, and
  `RingCSP.UnifSeg.ehatS` with `8ζ_j + q_j`, `4/K̂_j + q_j` and `q_j = c₀ log₂(2λ₀)/(2λ₀)`: the
  `8ζ_j` comes from the Chernoff grouping `RingCSP.Rcsp.grouping_chernoff` in place of the paper's
  `lem:grouping-balanced`, and the factor `2` in `q_j` from the segment count bound `s ≤ 2λ/λ₀` in
  place of the paper's `s ≤ λ/λ₀ + 1`.)

* `lem:sqrt-params`. `LemSqrtParams`, the three items (a), (b), (c) for the numbers above, under
  the paper's hypotheses on `x₀` (`x₀ ≥ 18` and `2^{x₀} ≥ c₀ + 5`), with `K̂_j = 2^{k̂_j}` added to
  (a) and `0 < ê_j` to (b). `c₀ = 0` is allowed (the paper's `c₀ ≥ 1` is not needed; this is
  stronger), here and in `LemAmplifyPieces`. The claim
  `ê_j = O(1/√(log K̂_j))` of (b) is stated explicitly as `ê_j ≤ 16 √((3x₀+6)/k̂_j)`
  (`k̂_j = log₂ K̂_j = kk x0 j`), which is what the proof gives and which implies the `O`-form.

* `lem:pieces`, as used by `lem:amplify-pieces`. `PiecesSpecP c₀`: for every `λ ≥ 1` the data of
  `RingCSP.Rcsp.PiecesData c₀ c₀ λ` (pieces summing to the crossing test, with row and column
  factorizations and value bounds) **with the paper's rank bound**
  `c^row_θ + c^col_θ ≤ 2√2 λ + c₀ log₂(2λ)` in place of the development's weaker
  `2√2 λ + D_P φ(λ)`. It is a hypothesis of `LemAmplifyPieces`, as `PiecesSpec` is of
  `RingCSP.Rcsp.amplifyS`, and `LemPiecesP : ∃ c₀ ≥ 1, PiecesSpecP c₀` is proved (from the
  development's `lem:pieces`, `RingCSPSpecSteps.LemPieces`), which gives the unconditional
  `LemAmplifyPiecesU`. Deviation: the paper's `lem:pieces` gives values of at most `(2λ)^{c₀}` bits
  each, computed in time `2^{c₀λ}`; `PiecesData` instead bounds the bit length of every value by
  `2^{c₀λ}` (values `≤ 2^{2^{c₀λ}}` in absolute value, i.e. the time budget used as the bit budget),
  which is weaker and is what the operation count needs (a value of `b` bits is written with `O(b)`
  operations), and has no time field (computing a value is free in the program model).
  `RingCSP.UnifSeg.RankP` is the same rank bound; the development proves it for its own tables
  (`RingCSP/UnifSeg/STabP.lean`, `tab_propsP`).

* `lem:amplify-pieces`. `LemAmplifyPieces`, with the paper's `e' = (1/√2 + 3ζ_j + q_j)e + q_j +
  3/K̂_j` and the paper's factors `M_{K̂_j} → M_{K̂_{j+1}}`. The real `Ĉ₀ ≥ 1` depends only on `c₀`
  and `x₀`, as in the paper, which is expressed by the order of the quantifiers: `∃ Ĉ₀` comes
  before the hypothesis `PiecesSpecP c₀`. `LemAmplifyPiecesU` discharges that hypothesis.

* `lem:general`. `LemGeneral` and `LemGeneralCalls`, for **every** `K ≥ 256`, `e ∈ (0,1]` and
  nondecreasing `M : {1,2,…} → [1,∞)` and every algorithm achieving `e` for `K` with factor `M`
  (the development has `RingCSP.Rcsp.general`/`general_S` only for a constant `M` and for
  `M(λ) = 2^{Dφ(λ)}`; a material difference). The paper's
  bound `2^{3eL + O(L/K² + BK⁷)} M(L + 5K³B) poly(L)` is stated with the explicit constants of the
  proof, `genBound`: `2^{(3e + 2/K²)L + 8K⁵B} · M(⌈L + 5K³B⌉) · (L+1)²`. This implies the paper's
  form (`2L/K² + 8K⁵B ≤ 8(L/K² + BK⁷)` for `K ≥ 256`, `B ≥ 1`), and no `O` or `poly` is left
  unquantified. `LemGeneralCalls` assumes achievability only for `λ ≤ ⌈L + 5K³B⌉`, which is the
  paper's clause "it calls `𝓑` on `(K,λ)`-instances with `λ ≤ L + 5K³B`"; `LemGeneral` follows
  from it. Deviations: the instance is a `Reduced` `RingCSPSpec.Shape` (the paper's standing assumption
  after its linear-time reduction), `M` is applied at `⌈L + 5K³B⌉` since the paper's `M` is defined
  on integers, and `poly(L)` is `(L+1)²`. In the program model the grouping `π` is fixed for each
  shape (non-uniform: a program exists for each instance), so the paper's search over the
  `2^{K⁷}` candidate groupings is absent, and the exponent has `8K⁵B` where the paper has
  `O(BK⁷)` (stronger). "Operations" means the length of the straight-line program: searches,
  index computations and other bookkeeping of the paper's algorithm cost nothing.
-/

@[expose] public section

namespace RingCSPSpecLastA

open RingCSPSpec RingCSP.Rcsp

/-! ## `def:achievable` with a factor `M` -/

/-- Paper `def:achievable`: an algorithm achieves `e` for `K` with factor `M`, in the straight-line
program model (`OCost`): for every integer `λ ≥ 1` and all edge domain sizes `1 ≤ d E ≤ 2^λ`, the
partition function of the normal form has a program of length at most `2^{eK²λ} M(λ)`. -/
def AchievableF (K : ℕ) (e : ℝ) (M : ℕ → ℝ) : Prop :=
  ∀ lam : ℕ, 1 ≤ lam → ∀ d : Sym2 (Fin K) → ℕ, (∀ E, ¬ E.IsDiag → 1 ≤ d E ∧ d E ≤ 2 ^ lam) →
    OCost (ZNF K d) ⌊(2 : ℝ) ^ (e * (K : ℝ) ^ 2 * lam) * M lam⌋₊

/-- `AchievableF` restricted to widths `λ ≤ Λ`: the algorithm is only used on `(K,λ)`-instances
with `λ ≤ Λ`. -/
def AchievableFUpTo (K : ℕ) (e : ℝ) (M : ℕ → ℝ) (Lam : ℕ) : Prop :=
  ∀ lam : ℕ, 1 ≤ lam → lam ≤ Lam → ∀ d : Sym2 (Fin K) → ℕ,
    (∀ E, ¬ E.IsDiag → 1 ≤ d E ∧ d E ≤ 2 ^ lam) →
    OCost (ZNF K d) ⌊(2 : ℝ) ^ (e * (K : ℝ) ^ 2 * lam) * M lam⌋₊

/-- For a constant factor, `AchievableF` is the development's `Achievable` (paper: "with constant
`κ`"), up to commutativity of the product `2^{eK²λ} κ` under the floor. -/
def AchievableFConst : Prop :=
  ∀ (K : ℕ) (e κ : ℝ), AchievableF K e (fun _ => κ) ↔ Achievable K e κ

/-- The paper's factor `M_J(λ) = (J(λ+1))^{Ĉ J²}`. -/
noncomputable def Mfac (Chat : ℝ) (J lam : ℕ) : ℝ := ((J : ℝ) * ((lam : ℝ) + 1)) ^ (Chat * (J : ℝ) ^ 2)

/-! ## `eq:sqrt-params`: the numbers of the recursion -/

/-- `λ_{0,j} = 2^{2x₀+j}` (`= RingCSP.UnifSeg.lam0 x0 j`). -/
def lam0P (x0 j : ℕ) : ℕ := 2 ^ (2 * x0 + j)

/-- `q_j = c₀ log₂(2λ_{0,j}) / (4 λ_{0,j})`, with the paper's denominator `4λ_{0,j}`. -/
noncomputable def qP (c₀ x0 j : ℕ) : ℝ :=
  (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ)) / (4 * (lam0P x0 j : ℝ))

/-- `ê_0 = 1/2`, `ê_{j+1} = (1/√2 + 3ζ_j + q_j) ê_j + q_j + 3/K̂_j`: the paper's recursion, with
the paper's constants `3ζ_j` and `3/K̂_j`. -/
noncomputable def ehatP (c₀ x0 : ℕ) : ℕ → ℝ
  | 0 => 1 / 2
  | j + 1 => (1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j) * ehatP c₀ x0 j + qP c₀ x0 j +
      3 / (Khat x0 j : ℝ)

/-- The display `eq:sqrt-params`: the defining equations of `K̂_j`, `ĝ_j`, `ζ_j`, `λ_{0,j}`, `q_j`
and `ê_j`. Definitional: it holds by unfolding the definitions, and only records that they are the
paper's. -/
def EqSqrtParams (c₀ x0 : ℕ) : Prop :=
  Khat x0 0 = 2 ^ x0 ∧
  (∀ j, ghat x0 j = 2 ^ (3 * j + x0) * Khat x0 j) ∧
  (∀ j, Khat x0 (j + 1) = ghat x0 j ^ 2) ∧
  (∀ j, zeta j = 1 / (2 : ℝ) ^ (j + 5)) ∧
  (∀ j, lam0P x0 j = 2 ^ (2 * x0 + j)) ∧
  (∀ j, qP c₀ x0 j = (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ)) / (4 * (lam0P x0 j : ℝ))) ∧
  ehatP c₀ x0 0 = 1 / 2 ∧
  (∀ j, ehatP c₀ x0 (j + 1) = (1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j) * ehatP c₀ x0 j +
    qP c₀ x0 j + 3 / (Khat x0 j : ℝ))

/-! ## `lem:sqrt-params` -/

/-- Paper `lem:sqrt-params`, for the numbers of `eq:sqrt-params`, under the paper's hypotheses on
`x₀` (an integer `x₀ ≥ 18` with `2^{x₀} ≥ c₀ + 5`), with `k̂_j = log₂ K̂_j = kk x0 j`:

(a) `K̂_j = 2^{k̂_j}`, `x₀ 2^j ≤ k̂_j ≤ (3x₀+6) 2^j` and `K̂_j < K̂_{j+1} ≤ K̂_j^{10}`;

(b) `0 < ê_j`, `ê_j ≤ 1/2`, `ê_j ≤ 2^{4-j/2}`, and (the explicit form of `ê_j = O(1/√(log K̂_j))`)
`ê_j ≤ 16 √((3x₀+6)/k̂_j)`;

(c) `K̂_j ∣ ĝ_j`, `1/ĝ_j ≤ ζ_j`, `2ζ_j² ĝ_j ≥ K̂_j ln(2 ĝ_j K̂_j)`,
`log₂(2λ_{0,j}) ≤ 2 log₂ K̂_{j+1}` and `c₀ λ_{0,j} ≤ K̂_{j+1}²`. -/
def LemSqrtParams : Prop :=
  ∀ c₀ x0 : ℕ, 18 ≤ x0 → c₀ + 5 ≤ 2 ^ x0 → ∀ j : ℕ,
    (Khat x0 j = 2 ^ kk x0 j ∧ x0 * 2 ^ j ≤ kk x0 j ∧ kk x0 j ≤ (3 * x0 + 6) * 2 ^ j ∧
      Khat x0 j < Khat x0 (j + 1) ∧ Khat x0 (j + 1) ≤ Khat x0 j ^ 10) ∧
    (0 < ehatP c₀ x0 j ∧ ehatP c₀ x0 j ≤ 1 / 2 ∧ ehatP c₀ x0 j ≤ (2 : ℝ) ^ (4 - (j : ℝ) / 2) ∧
      ehatP c₀ x0 j ≤ 16 * Real.sqrt ((3 * (x0 : ℝ) + 6) / (kk x0 j : ℝ))) ∧
    (Khat x0 j ∣ ghat x0 j ∧ 1 / (ghat x0 j : ℝ) ≤ zeta j ∧
      (Khat x0 j : ℝ) * Real.log (2 * (ghat x0 j : ℝ) * (Khat x0 j : ℝ)) ≤
        2 * zeta j ^ 2 * (ghat x0 j : ℝ) ∧
      Real.logb 2 (2 * (lam0P x0 j : ℝ)) ≤ 2 * Real.logb 2 (Khat x0 (j + 1) : ℝ) ∧
      (c₀ : ℝ) * (lam0P x0 j : ℝ) ≤ (Khat x0 (j + 1) : ℝ) ^ 2)

/-! ## `lem:pieces` with the paper's rank bound, as used by `lem:amplify-pieces` -/

/-- Paper `lem:pieces`, with its rank bound `c^row_θ + c^col_θ ≤ 2√2 λ + c₀ log₂(2λ)`: the data of
`RingCSP.Rcsp.PiecesData c₀ c₀ λ` together with that bound. -/
def PiecesSpecP (c₀ : ℕ) : Prop :=
  ∀ lam : ℕ, 1 ≤ lam → ∃ pd : PiecesData c₀ c₀ lam, ∀ θ,
    ((pd.cr θ + pd.cc θ : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * (lam : ℝ) + (c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ))

/-- Paper `lem:pieces`, in the form used by `lem:amplify-pieces`: some `c₀ ≥ 1` has
`PiecesSpecP c₀`. -/
def LemPiecesP : Prop := ∃ c₀ : ℕ, 1 ≤ c₀ ∧ PiecesSpecP c₀

/-! ## `lem:amplify-pieces` -/

/-- Paper `lem:amplify-pieces`: there is a real `Ĉ₀ ≥ 1`, depending only on `c₀` and `x₀` (it is
chosen before the hypothesis `PiecesSpecP c₀`), such that, if `PiecesSpecP c₀`, for every real
`Ĉ ≥ Ĉ₀`, every integer `j ≥ 0` and every `e ∈ (0,1]`, with `K = K̂_j` and
`K' = K̂_{j+1}`: if `e` is achievable for `K` with factor `M_K`, then
`e' = (1/√2 + 3ζ_j + q_j) e + q_j + 3/K` is achievable for `K'` with factor `M_{K'}`. -/
def LemAmplifyPieces : Prop :=
  ∀ c₀ x0 : ℕ, 18 ≤ x0 → c₀ + 5 ≤ 2 ^ x0 →
    ∃ C0 : ℝ, 1 ≤ C0 ∧ (PiecesSpecP c₀ →
      ∀ Chat : ℝ, C0 ≤ Chat → ∀ (j : ℕ) (e : ℝ), 0 < e → e ≤ 1 →
        AchievableF (Khat x0 j) e (Mfac Chat (Khat x0 j)) →
        AchievableF (Khat x0 (j + 1))
          ((1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j) * e + qP c₀ x0 j + 3 / (Khat x0 j : ℝ))
          (Mfac Chat (Khat x0 (j + 1))))

/-- Paper `lem:amplify-pieces` with the `c₀` of `lem:pieces` (no hypothesis left): there is
`c₀ ≥ 1` such that for every integer `x₀ ≥ 18` with `2^{x₀} ≥ c₀ + 5` there is a real `Ĉ₀ ≥ 1`
such that for every `Ĉ ≥ Ĉ₀`, `j ≥ 0`, `e ∈ (0,1]`, achievability of `e` for `K̂_j` with factor
`M_{K̂_j}` gives achievability of `e'` for `K̂_{j+1}` with factor `M_{K̂_{j+1}}`. -/
def LemAmplifyPiecesU : Prop :=
  ∃ c₀ : ℕ, 1 ≤ c₀ ∧ ∀ x0 : ℕ, 18 ≤ x0 → c₀ + 5 ≤ 2 ^ x0 →
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ Chat : ℝ, C0 ≤ Chat → ∀ (j : ℕ) (e : ℝ), 0 < e → e ≤ 1 →
      AchievableF (Khat x0 j) e (Mfac Chat (Khat x0 j)) →
      AchievableF (Khat x0 (j + 1))
        ((1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j) * e + qP c₀ x0 j + 3 / (Khat x0 j : ℝ))
        (Mfac Chat (Khat x0 (j + 1)))

/-! ## `lem:general` -/

/-- The explicit form of the paper's bound
`2^{3eL + O(L/K² + BK⁷)} M(L + 5K³B) poly(L)` of `lem:general`. -/
noncomputable def genBound (K : ℕ) (e : ℝ) (M : ℕ → ℝ) (L B : ℝ) : ℕ :=
  ⌈(2 : ℝ) ^ ((3 * e + 2 / (K : ℝ) ^ 2) * L + 8 * (K : ℝ) ^ 5 * B) *
    M ⌈L + 5 * (K : ℝ) ^ 3 * B⌉₊ * (L + 1) ^ 2⌉₊

/-- Paper `lem:general`, with the clause that the algorithm is called only on `(K,λ)`-instances
with `λ ≤ L + 5K³B`: for every integer `K ≥ 256`, real `e ∈ (0,1]` and nondecreasing
`M : {1,2,…} → [1,∞)`, an algorithm that achieves `e` for `K` with factor `M` on the widths
`λ ≤ ⌈L + 5K³B⌉` gives, for every instance of total width `L` and largest constraint width `B`, a
program for its partition function of length at most
`2^{(3e + 2/K²)L + 8K⁵B} M(⌈L + 5K³B⌉) (L+1)²`. -/
def LemGeneralCalls : Prop :=
  ∀ K : ℕ, 256 ≤ K → ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ M : ℕ → ℝ, (∀ n, 1 ≤ M n) → Monotone M →
    ∀ S : Shape, S.Reduced →
      AchievableFUpTo K e M ⌈S.totalWidth + 5 * (K : ℝ) ^ 3 * S.maxWidth⌉₊ →
      OCost (specZ S) (genBound K e M S.totalWidth S.maxWidth)

/-- Paper `lem:general`. -/
def LemGeneral : Prop :=
  ∀ K : ℕ, 256 ≤ K → ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ M : ℕ → ℝ, (∀ n, 1 ≤ M n) → Monotone M →
    AchievableF K e M → ∀ S : Shape, S.Reduced →
      OCost (specZ S) (genBound K e M S.totalWidth S.maxWidth)

end RingCSPSpecLastA
