/-
Paper II (`../paper/main.tex`): frozen statements of batch 1.

Statements only (`def … : Prop`), no proofs. Tiers as in `../../DESIGN.md` §2.4:
* **M** pure mathematics, stated exactly;
* **R** reduction correctness: the paper's construction is defined explicitly (never existentially)
  and the statement asserts the identities, class membership, sizes and exponent arithmetic;
* **O** operations over every commutative ring (`slp`, G1 Part A);
* **T** running time against an abstract `TimeModel` (stated and frozen, not to be proved until a
  machine model instantiates `TimeModel`).

Environments of batch 1 and their statements.

| Label | Statements | Tier | Uses `TandonHyp` |
|---|---|---|---|
| thm:engine | `ThmEngine`, bridge obligations `SlpRcspIff`, `EngineBridge` | O | no |
| thm:tandon | `ThmTandon` (= `TandonHyp`, Defs §D) | hypothesis (T) | it is the hypothesis |
| lem:size-cost | `LemSizeCostI` (M), `LemSizeCostII` (R), `LemSizeCostGammaTime` (T) | M, R, T | no |
| lem:surjections | `LemSurjections` | M | no |
| lem:reciprocity | `LemReciprocity` | M | no |
| lem:wide-exponents | `LemWideExponents` | M | no |
| lem:truncation | `LemTruncation` | M | no |
| lem:network | `LemNetworkOps` (O), `LemNetworkTime` (T) | O, T | no |
| lem:sparsification | `LemSparsificationM` (M), `LemSparsification` (M + T) | M, T | no |
| lem:polynomial-values | `LemPolynomialValuesR` (R), `LemPolynomialValues` (T) | R, T | yes (T only) |

Sanity obligation of the design (DESIGN.md §2.3): `SlpIntWithinTrivial`.

Deviations common to all statements of this file (each docstring lists its own).
1. Space bounds ("space `L^{O(1)}`", "polynomial space", "space `poly(p)`") are out of scope
   (DESIGN.md §2.6).
2. `O(·)` and `poly(·)` are read with constants chosen after the fixed parameters and before
   everything else (DESIGN.md §2.2); `2^{O(E)}` time is `TimeModel.WithinExp` (`2^{K(E+1)}`).
3. Sets of constraints are lists (repetition allowed, which is harmless: the paper's sets of
   constraints are indexed families).
4. `thm:engine` and the O-form of `lem:network` are statements about straight-line programs
   (non-uniform algebraic complexity, as in G1 Part A), not about a uniform RAM.
5. Finite inputs (DESIGN.md §2.3, defect fix of 2026-12-29): every input of a T statement is a
   finite object that the time model reads. Instances of `thm:tandon` type are canonical
   (`OrderInst.Canonical`) in `ThmTandon` (= `TandonHyp`) and `LemPolynomialValues`; inputs "given by
   a description" are binary words (`Word`) whose skeleton must be computable within the stated
   bound (`LemNetworkTime`). Changed statements: `ThmTandon`/`TandonHyp`, `LemPolynomialValues`,
   `LemNetworkTime` (re-review required).
6. lem:sparsification restated 2026-12-29 after the owner's change of the lemma (main.tex,
   Gaspers arXiv:2612.34699v1, Sec. 7.2): `Sparsification.Spec`, `Sparsification.Time`,
   `LemSparsificationM`, `LemSparsification` (new reviews required).
-/
import PaperII.Defs
import RingCSP.Rcsp.ThmRcspSqrt

namespace PaperII.Batch1

open RingCSPSpec RingCSPSpecGroup2 Polynomial

/-! ## thm:engine -/

/-- The paper's standing form for bounds in total width (Preliminaries, "Model of computation"):
every constraint has positive width (here: nonempty scope, as every domain has at least two
values), every variable has at least two values and lies in some scope. Unlike
`RingCSPSpec.Shape.Reduced` it does not require a constraint (`m = 0` is allowed; then `n = 0`). -/
def PaperReduced (S : Shape) : Prop :=
  (∀ c, (S.scope c).Nonempty) ∧ (∀ x, 2 ≤ S.dom x) ∧ ∀ x, ∃ c, x ∈ S.scope c

/-- **thm:engine** (Gaspers, Ring CSPs). Tier **O**. Does not depend on `TandonHyp`.

Paper: "The partition function of an instance of Ring CSP with total width `L` and largest
constraint width `B_w` can be computed with `2^{O(L/√log(2+L/B_w))}` operations and in space
`L^{O(1)}`."

Formal: one constant `c > 0` and, for every shape in the paper's reduced form, a straight-line
program (G1's `OInstr`: `0`, `1`, negation, addition, multiplication, constraint values) of length
at most `2^{c L / √log₂(2 + L/B_w)}` whose last result is `Z` over every commutative ring and every
choice of constraint functions.

Deviations. (a) Operations are straight-line programs that may depend on the shape (algebraic
complexity, G1 Part A), not a uniform RAM; a straight-line program cannot branch on ring values,
which matches "accesses `R` only through these steps". (b) Stated for reduced instances, as the
paper's convention says ("Bounds in terms of the total width are stated for instances in which
…"); the reduction of other instances is a separate linear-time step of the paper. (c) `2^{O(E)}`
is read as `2^{cE}` (stronger than `2^{c(E+1)}`; true here, as `L ≥ 1` when `m ≥ 1`, and `L = 0`
gives the bound `1`, met by the program `[one]`). (d) Space is out of scope. -/
def ThmEngine : Prop :=
  ∃ c : ℝ, 0 < c ∧ slp.Within rcspProblem {S | PaperReduced S}
    (fun S => engineBound c S.totalWidth S.maxWidth)

/-- Bridge obligation 1 for `thm:engine` (DESIGN.md §2.3): the `slp` cost model on the Ring CSP
problem is G1's `ComputesWithin`. -/
def SlpRcspIff : Prop :=
  ∀ (F : Set Shape) (T : Shape → ℝ),
    slp.Within rcspProblem F T ↔ ∃ A : Alg, ∀ S ∈ F, ComputesWithin A S (T S)

/-- Bridge obligation 2 for `thm:engine`: the proved G1 theorem (`RingCSP.Rcsp.thm_rcsp_sqrt`)
implies the paper's form. The case `m = 0` (excluded by `Shape.Reduced`, allowed by
`PaperReduced`) is handled separately by the program `[one]`. -/
def EngineBridge : Prop := ThmRcspSqrt → ThmEngine

/-! ## thm:tandon -/

/-- **thm:tandon** (Tandon). Tier: **hypothesis** (T-type), never an axiom.

Paper: "Let `B ≥ 1` and `C ≥ 1` be fixed. Let `𝓘` be an instance of Ring CSP over `ℚ` with `n0`
variables, each with an interval of integers between `0` and `n0^C` as its domain, whose
constraints are `m0` comparisons and `r` further order-invariant constraints on at most `B`
variables each. If `𝓘` has a binary encoding of length `n0^{O(1)}`, then `Z(𝓘)` can be computed in
polynomial space, in time `2^{O(τ̂(n0+r))}` and in time `2^{O(τ(n0+m0+r))}`."

Formal: `TandonHyp M` of `Defs.lean` §D, unchanged (reviewed here as the statement of
`thm:tandon`): for all `B, C ≥ 1` and every encoding exponent `c`, both time bounds on the
canonical instances `I` with `I.InClass B C` and `I.encLen ≤ I.n0 ^ c`.

Deviations. (a) Space clause out of scope. (b) Constraint functions are defined on all integer
assignments of their scopes (DESIGN.md §3.2; no loss, an order-invariant function on a box extends
to one on `ℤ^scope`). (c) The encoding is the explicit `OrderInst.encLen` (domains, comparisons,
tables of the further constraints on their boxes), polynomially equivalent to any reasonable
binary encoding for fixed `B, C`. (d) Intervals may be empty (`hi < lo`, `Z = 0`), as the paper
allows any interval. (e) Finite inputs (DESIGN.md §2.3): only canonical instances
(`OrderInst.Canonical`) are quantified over, so that an instance is determined by its encoding
(otherwise the values at order types not realised in the box are input data that the encoding does
not contain); every instance has a canonical version `OrderInst.canon` with the same encoding,
class and `Z` (`OrderInst.encLen_canon`, `OrderInst.InClass_canon`, `OrderInst.Z_canon`). Every statement that uses `thm:tandon` takes `ThmTandon M` (equivalently
`TandonHyp M`) as a hypothesis and says so. -/
def ThmTandon (M : TimeModel) : Prop := TandonHyp M

/-! ## lem:size-cost -/

namespace SizeCost

variable (I : Inst ℚ) {k : ℕ} (w : Fin k → Fin I.S.n) (θ : Fin k → Fin 2) (κ : Fin k → ℕ)

/-- The index `c - m` of a new constraint `c ≥ m`. -/
def idx (c : Fin (I.S.m + k)) (h : ¬ (c : ℕ) < I.S.m) : Fin k :=
  ⟨(c : ℕ) - I.S.m, by have := c.isLt; omega⟩

/-- The shape of `𝓘[j, j']`: the variables of `𝓘`, its constraints `0, …, m-1`, and constraint
`m + i` on the single variable `w i`. -/
def shape : Shape where
  n := I.S.n
  m := I.S.m + k
  dom := I.S.dom
  dom_pos := I.S.dom_pos
  scope c := if h : (c : ℕ) < I.S.m then I.S.scope ⟨c, h⟩
    else {w (idx I c h)}

/-- **The construction `𝓘[j, j']`** of lem:size-cost: `𝓘` with, for every `x = w i ∈ W`, a further
constraint on `x` with value `j j'^{κ_x}` at `θ_x` and `1` at `1 - θ_x`. (The variable `w i` is
Boolean, `dom (w i) = 2`, under the hypotheses of the lemma; its value is compared with `θ i` as a
natural number.) -/
def inst (j j' : ℤ) : Inst ℚ where
  S := shape I w
  f c y :=
    if h : (c : ℕ) < I.S.m then
      I.f ⟨c, h⟩ (fun x => y ⟨x.1, by simp only [shape, h, ↓reduceDIte]; exact x.2⟩)
    else
      if ((y ⟨w (idx I c h), by simp only [shape, h, ↓reduceDIte]; exact Finset.mem_singleton_self _⟩ : Fin _) : ℕ) = (θ (idx I c h) : ℕ)
      then (j : ℚ) * (j' : ℚ) ^ κ (idx I c h)
      else 1

/-- `Ψ(𝒥) = Σ_φ μ(φ) Π_c f_c(φ|_{S_c})` for an instance `𝒥` over `ℚ`, values mapped into a
`ℚ`-algebra `R`. -/
noncomputable def Psi {R : Type} [CommRing R] [Algebra ℚ R] (J : Inst ℚ)
    (μ : J.S.FullAssign → R) : R :=
  ∑ φ : J.S.FullAssign, μ φ * ∏ c : Fin J.S.m, algebraMap ℚ R (J.f c (fun x => φ x))

/-- `W_φ`, as a set of indices `i` (the variable `w i` has value `θ i`). -/
def Wset (φ : I.S.FullAssign) : Finset (Fin k) :=
  Finset.univ.filter fun i => ((φ (w i) : Fin _) : ℕ) = (θ i : ℕ)

/-- `Ψ_{s,h}`: the part of `Ψ(𝓘)` over the assignments with `|W_φ| = s` and `κ(W_φ) = h`. -/
noncomputable def PsiSH {R : Type} [CommRing R] [Algebra ℚ R] (μ : I.S.FullAssign → R)
    (s h : ℤ) : R :=
  ∑ φ ∈ Finset.univ.filter (fun φ : I.S.FullAssign =>
      ((Wset I w θ φ).card : ℤ) = s ∧ ((∑ i ∈ Wset I w θ φ, κ i : ℕ) : ℤ) = h),
    μ φ * ∏ c : Fin I.S.m, algebraMap ℚ R (I.f c (fun x => φ x))

end SizeCost

/-- `ν_{s,j}` (proof of lem:size-cost): the entries of the inverse of the matrix `(j^s)` with rows
`j ∈ [D+1]` and columns `s ∈ {0, …, D}`; rows `s`, columns `j`; `0` outside these ranges. -/
noncomputable def nu (D s j : ℕ) : ℚ :=
  if h : s ≤ D ∧ 1 ≤ j ∧ j ≤ D + 1 then
    (Matrix.vandermonde (fun i : Fin (D + 1) => (i : ℚ) + 1))⁻¹ ⟨s, by omega⟩ ⟨j - 1, by omega⟩
  else 0

/-- **The coefficients `γ^{s,h}_{j,j'}`** of lem:size-cost (from its proof): `ν_{s,j} ν'_{h,j'}`
with `ν` for the degree bound `N` and `ν'` for `N^{C+1}`, for `0 ≤ s ≤ N` and `0 ≤ h ≤ N^{C+1}`,
and `0` otherwise. They depend only on `N, C, s, h` (and on `j, j'`). -/
noncomputable def gamma (N C : ℕ) (s h : ℤ) (j j' : ℕ) : ℚ :=
  if 0 ≤ s ∧ s ≤ N ∧ 0 ≤ h ∧ h ≤ (N : ℤ) ^ (C + 1) then
    nu N s.toNat j * nu (N ^ (C + 1)) h.toNat j'
  else 0

/-- **lem:size-cost (i)**. Tier **M** (with the paper's coefficients, so it is also the R identity
of the interpolation). Does not depend on `TandonHyp`.

Paper: for every commutative ring `R ⊇ ℚ` and every `μ : Dom(X) → R`, there are rationals
`γ^{s,h}_{j,j'}` depending only on `N, C, s, h` such that, for all integers `s, h`,
`Ψ_{s,h} = Σ_{j ∈ [N+1]} Σ_{j' ∈ [N^{C+1}+1]} γ^{s,h}_{j,j'} Ψ(𝓘[j,j'])`.

Formal: `𝓘` is a general Ring CSP instance over `ℚ` (G1 `Shape` + `Fns`); `W` is given as an
injective map `w : Fin k → Fin n` onto Boolean variables (`dom = 2`), `k ≤ N`; `θ`, `κ ≤ N^C`;
`R ⊇ ℚ` is a commutative `ℚ`-algebra; `γ` is the explicit `gamma` (not existential).

Deviations. (a) "`R ⊇ ℚ`" is read as "`R` is a `ℚ`-algebra" (equivalent for commutative rings
with identity). (b) The time `N^{O(1)}` for computing `γ` is the separate T statement
`LemSizeCostGammaTime`. -/
def LemSizeCostI : Prop :=
  ∀ (C N : ℕ), 1 ≤ C → 1 ≤ N →
  ∀ (I : Inst ℚ) (k : ℕ) (w : Fin k → Fin I.S.n) (θ : Fin k → Fin 2) (κ : Fin k → ℕ),
    k ≤ N → Function.Injective w → (∀ i, I.S.dom (w i) = 2) → (∀ i, κ i ≤ N ^ C) →
    ∀ (R : Type) [CommRing R] [Algebra ℚ R] (μ : I.S.FullAssign → R) (s h : ℤ),
      SizeCost.PsiSH I w θ κ μ s h =
        ∑ j ∈ Finset.Icc 1 (N + 1), ∑ j' ∈ Finset.Icc 1 (N ^ (C + 1) + 1),
          algebraMap ℚ R (gamma N C s h j j') *
            SizeCost.Psi (SizeCost.inst I w θ κ (j : ℤ) (j' : ℤ)) μ

/-- A binary encoding length of a general Ring CSP instance over `ℚ`: the domain sizes, and every
constraint as its scope and its table of values (DESIGN.md §2.5). -/
def Inst.encLen (I : Inst ℚ) : ℕ :=
  I.S.n + (∑ x, Nat.size (I.S.dom x)) +
    ∑ c, ((I.S.scope c).card * (Nat.size I.S.n + 1) +
      ∑ y : I.S.Assign (I.S.scope c), ratBits (I.f c y))

/-- **lem:size-cost (ii)**. Tier **R**. Does not depend on `TandonHyp`.

Paper: "The instance `𝓘[j,j']` has the variables of `𝓘` and at most `N` further constraints, each on
one variable of `W`; its total width grows by at most `N` and its encoding by `N^{O(1)}` bits."

Formal: for `j ∈ [N+1]`, `j' ∈ [N^{C+1}+1]` (the values used in (i)): same variables and domains,
the first `m` constraints have their old scopes, at most `N` new constraints each with scope
`{w i}`, total width at most `L + N`, and `encLen` grows by at most `(N+1)^d (⌈log₂(n+1)⌉ + 1)`,
`d` depending only on `C`.

Deviations. (a) The encoding is the explicit `Inst.encLen`. (b) "`N^{O(1)}` bits" is read as
`(N+1)^d (size n + 1)` for the `j, j'` of (i): each new constraint must name its variable, which
takes `Θ(log n)` bits, and `n` is not bounded in terms of `N` in the lemma (in every use of the
paper `n = O(S)` and `N = O(S)`, so the difference is immaterial there). The paper's proof bounds
the new values by `O(N^C log N)` bits each. -/
def LemSizeCostII : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ d : ℕ, ∀ N : ℕ, 1 ≤ N →
  ∀ (I : Inst ℚ) (k : ℕ) (w : Fin k → Fin I.S.n) (θ : Fin k → Fin 2) (κ : Fin k → ℕ),
    k ≤ N → Function.Injective w → (∀ i, I.S.dom (w i) = 2) → (∀ i, κ i ≤ N ^ C) →
    ∀ j j' : ℕ, 1 ≤ j → j ≤ N + 1 → 1 ≤ j' → j' ≤ N ^ (C + 1) + 1 →
      (SizeCost.inst I w θ κ j j').S.n = I.S.n ∧
      (∀ x : Fin I.S.n, (SizeCost.inst I w θ κ j j').S.dom x = I.S.dom x) ∧
      (SizeCost.inst I w θ κ j j').S.m ≤ I.S.m + N ∧
      (∀ c : Fin (SizeCost.inst I w θ κ j j').S.m, ∀ hc : (c : ℕ) < I.S.m,
        (SizeCost.inst I w θ κ j j').S.scope c = I.S.scope ⟨c, hc⟩) ∧
      (∀ c : Fin (SizeCost.inst I w θ κ j j').S.m, I.S.m ≤ (c : ℕ) →
        ∃ i : Fin k, (SizeCost.inst I w θ κ j j').S.scope c = {w i}) ∧
      (SizeCost.inst I w θ κ j j').S.totalWidth ≤ I.S.totalWidth + N ∧
      Inst.encLen (SizeCost.inst I w θ κ j j') ≤
        Inst.encLen I + (N + 1) ^ d * (Nat.size I.S.n + 1)

/-- The problem "compute `γ^{s,h}_{j,j'}` from `(N, s, h, j, j')`" for fixed `C`; integers in
binary. -/
noncomputable def gammaProblem (C : ℕ) : Problem where
  Inp := ℕ × ℤ × ℤ × ℕ × ℕ
  Out := ℚ
  spec x := gamma x.1 C x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  size x := Nat.size x.1 + intBits x.2.1 + intBits x.2.2.1 + Nat.size x.2.2.2.1 +
    Nat.size x.2.2.2.2

/-- **lem:size-cost (i), time clause**. Tier **T** (stated, not to be proved in this model). Does
not depend on `TandonHyp`.

Paper: the `γ^{s,h}_{j,j'}` are "computable in time `N^{O(1)}`".

Deviation. The bound is `K (N + size + 1)^d`, where `size` is the binary length of
`(N, s, h, j, j')`: a machine must read `s, h, j, j'`, which may be arbitrarily long integers (for
which `γ = 0`); for the values used in (i) the input length is `O(C log N)` and the bound is
`N^{O(1)}` as in the paper. -/
def LemSizeCostGammaTime (M : TimeModel) : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ (d : ℕ) (K : ℝ), 0 < K ∧
    M.Within (gammaProblem C) {x | 1 ≤ x.1}
      (fun x => K * ((x.1 : ℝ) + (gammaProblem C).size x + 1) ^ d)

/-! ## lem:surjections -/

/-- `Z(𝓘^{(q)})`: every variable of `Fin n` has domain `{0, …, q-1}`; constraints `cs`. -/
def boxZ {R : Type} [CommRing R] {n : ℕ} (cs : List (OrderConstraint n R)) (q : ℕ) : R :=
  ∑ a : Fin n → Fin q, (cs.map fun c => c.f fun x => ((a x : ℕ) : ℤ)).prod

/-- `Z_j`: the sum over the surjections `a : Fin n → {0, …, j-1}` of the product of the constraint
values. -/
def surjZ {R : Type} [CommRing R] {n : ℕ} (cs : List (OrderConstraint n R)) (j : ℕ) : R :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin n → Fin j => Function.Surjective a),
    (cs.map fun c => c.f fun x => ((a x : ℕ) : ℤ)).prod

/-- **lem:surjections** (Tandon). Tier **M**. Does not depend on `TandonHyp`.

Paper: `V` a set of `n ≥ 1` variables, `𝒞` order-invariant constraints with scopes in `V`, defined
on all integer assignments, values in a commutative ring `R`; then for every integer `q ≥ 0`,
`Z(𝓘^{(q)}) = Σ_{j=0}^n C(q,j) Z_j`, and for `j ∈ {0, …, n}`,
`Z_j = Σ_{i=0}^j (-1)^{j-i} C(j,i) Z(𝓘^{(i)})`.

Formal: `V = Fin n`; `𝒞` is a list of `OrderConstraint n R` (order-invariance is part of the
structure); comparisons are among them, as order-invariant constraints.

Deviations: none beyond the common ones (rings in universe 0). -/
def LemSurjections : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ), 1 ≤ n → ∀ cs : List (OrderConstraint n R),
    (∀ q : ℕ, boxZ cs q = ∑ j ∈ Finset.range (n + 1), (q.choose j : R) * surjZ cs j) ∧
    (∀ j : ℕ, j ≤ n →
      surjZ cs j = ∑ i ∈ Finset.range (j + 1), (-1 : R) ^ (j - i) * (j.choose i : R) * boxZ cs i)

/-! ## lem:reciprocity -/

namespace Reciprocity

variable {n : ℕ} (D : Digraph (Fin n))

/-- `e_j(D)`: surjections `U → {0, …, j-1}` that increase strictly along every arc. -/
noncomputable def eStrict (j : ℕ) : ℕ :=
  Nat.card {a : Fin n → Fin j // Function.Surjective a ∧ ∀ u v, D.Adj u v → a u < a v}

/-- `f_j(D)`: surjections `U → {0, …, j-1}` that increase weakly along every arc. -/
noncomputable def fWeak (j : ℕ) : ℕ :=
  Nat.card {a : Fin n → Fin j // Function.Surjective a ∧ ∀ u v, D.Adj u v → a u ≤ a v}

/-- `Ω̄_D(q)` extended to all integers by (eq:order-polynomials):
`Σ_{j=0}^{|U|} C(q,j) e_j(D)`, with the generalised binomial coefficient `Ring.choose`. -/
noncomputable def omegaBar (q : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), Ring.choose q j * (eStrict D j : ℤ)

/-- `Ω_D(q)` extended to all integers: `Σ_{j=0}^{|U|} C(q,j) f_j(D)`. -/
noncomputable def omega (q : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), Ring.choose q j * (fWeak D j : ℤ)

/-- Mutual reachability (directed paths in both directions, length `0` allowed). -/
def strongSetoid : Setoid (Fin n) where
  r u v := ReachIn D Set.univ u v ∧ ReachIn D Set.univ v u
  iseqv :=
    { refl := fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩ }

/-- `c(D)`: the number of strong components. -/
noncomputable def strongCount : ℕ := Nat.card (Quotient (strongSetoid D))

/-- `k(D)`: the number of weak components (components of the underlying undirected graph; loops
dropped). -/
noncomputable def weakCount : ℕ := kGraph (SimpleGraph.fromRel D.Adj)

end Reciprocity

/-- **lem:reciprocity** (reciprocity at `-1`). Tier **M**. Does not depend on `TandonHyp`.

Paper: `D` a directed graph with vertex set `U`. (i) If `D` has no directed cycle, then
`Ω̄_D(-1) = (-1)^{|U|}`; otherwise `Ω̄_D(-1) = 0`. (ii) If every arc of `D` lies on a directed
cycle of `D`, then `c(D) = k(D)` and `Ω_D(-1) = (-1)^{c(D)}`; otherwise `Ω_D(-1) = 0`.

Formal: `U = Fin n`, `D : Digraph (Fin n)` (loops allowed, a loop is a directed cycle; parallel arcs
do not affect any quantity here). `Ω̄_D, Ω_D` are the paper's extensions by
(eq:order-polynomials), with `e_j, f_j` counted directly; "no directed cycle" and "every arc on a
directed cycle" are `AcyclicOn D univ` and `CyclicOn D univ` of `Defs.lean` §F.

Deviations: none (the definition of `Ω̄_D(q)` for `q ≥ 0` as a count of maps to `[q]`, and its
agreement with the extension, are not part of the lemma and are not stated). -/
def LemReciprocity : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)),
    (AcyclicOn D Set.univ → Reciprocity.omegaBar D (-1) = (-1) ^ n) ∧
    (¬ AcyclicOn D Set.univ → Reciprocity.omegaBar D (-1) = 0) ∧
    (CyclicOn D Set.univ → Reciprocity.strongCount D = Reciprocity.weakCount D ∧
      Reciprocity.omega D (-1) = (-1) ^ Reciprocity.strongCount D) ∧
    (¬ CyclicOn D Set.univ → Reciprocity.omega D (-1) = 0)

/-! ## lem:wide-exponents -/

/-- **lem:wide-exponents**. Tier **M**. Does not depend on `TandonHyp`.

Paper: "Let `ε > 0` and `c ≥ 1` be fixed, and let `S ≥ 1`, `L ≥ 0`, `B_w ≥ 0` and `S'` be integers
with `B_w ≤ (S+L)^{1-ε}` and `S ≤ S' ≤ c(S+L)^c`. Then `E_w = O(τ̂(S) + L/√log(2+L))` and
`E'_w(S') = O(τ(S') + L/√log(2+L))`."

Formal: for real `ε > 0`, `c ≥ 1` there is `K > 0` with both inequalities `≤ K · (…)` for all
admissible `S, L, B_w, S'` (natural numbers, as all are `≥ 0`). `E_w, E'_w, τ̂, τ` are those of
`Defs.lean` §A.

Deviations: none (no `+1` is needed: the right-hand sides are positive for `S ≥ 1`). -/
def LemWideExponents : Prop :=
  ∀ ε c : ℝ, 0 < ε → 1 ≤ c → ∃ K : ℝ, 0 < K ∧
    ∀ S L Bw S' : ℕ, 1 ≤ S → (Bw : ℝ) ≤ ((S : ℝ) + L) ^ (1 - ε) → S ≤ S' →
      (S' : ℝ) ≤ c * ((S : ℝ) + L) ^ c →
      EW S L Bw ≤ K * (tauHat S + L / Real.sqrt (Real.logb 2 (2 + L))) ∧
      EW' S' S L Bw ≤ K * (tau S' + L / Real.sqrt (Real.logb 2 (2 + L)))

/-! ## lem:truncation -/

namespace Truncation

/-- An equality test `1[x = x']` of two words of a common length `b ≥ 1`. -/
structure EqTest where
  /-- Common length. -/
  b : ℕ
  /-- `b ≥ 1`. -/
  hb : 1 ≤ b
  /-- First word. -/
  x : Fin b → Bool
  /-- Second word. -/
  x' : Fin b → Bool

/-- A term `c_t Π_i 1[x_{t,i} = x'_{t,i}]`. -/
structure EqTerm where
  /-- The rational coefficient. -/
  c : ℚ
  /-- The tests (`M_t` of them). -/
  tests : List EqTest

/-- A finite sum `𝒮 = Σ_t c_t Π_i 1[x_{t,i} = x'_{t,i}]`, kept as a formal expression. -/
abbrev EqSum := List EqTerm

/-- The value of a test. -/
def EqTest.ind (t : EqTest) : ℚ := if t.x = t.x' then 1 else 0

/-- The value of `𝒮`. -/
def value (S : EqSum) : ℚ := (S.map fun T => T.c * (T.tests.map EqTest.ind).prod).sum

/-- `‖𝒮‖₁ = Σ_t |c_t|`. -/
def norm1 (S : EqSum) : ℚ := (S.map fun T => |T.c|).sum

/-- The degree `ρ + ⌈log₂(2b)⌉` of `𝔽_ρ` over `𝔽_2`: `|𝔽_ρ| = 2^{ρ + ⌈log(2b)⌉}`. -/
def fieldDeg (b ρ : ℕ) : ℕ := ρ + Nat.clog 2 (2 * b)

/-- `f_x(ξ) = Σ_{j=1}^b x_j ξ^{j-1}`. -/
def wordPoly {F : Type} [Field F] {b : ℕ} (x : Fin b → Bool) (ξ : F) : F :=
  ∑ j : Fin b, (if x j then 1 else 0) * ξ ^ (j : ℕ)

/-- `η_ρ(x, x')`: `0` for `ρ = 0`, `1[x = x']` for `ρ = b` (and above, never used), and for
`0 < ρ < b`, `|𝔽_ρ|^{-1} Σ_{ξ,ζ ∈ 𝔽_ρ} 1[f_x(ξ) = ζ] 1[f_{x'}(ξ) = ζ]` with `𝔽_ρ` the field
`GaloisField 2 (ρ + ⌈log₂(2b)⌉)` (any field of that size gives the same value). -/
noncomputable def eta (b : ℕ) (x x' : Fin b → Bool) (ρ : ℕ) : ℚ :=
  if ρ = 0 then 0
  else if b ≤ ρ then (if x = x' then 1 else 0)
  else
    (Nat.card {p : GaloisField 2 (fieldDeg b ρ) × GaloisField 2 (fieldDeg b ρ) //
        wordPoly x p.1 = p.2 ∧ wordPoly x' p.1 = p.2} : ℚ) /
      (Nat.card (GaloisField 2 (fieldDeg b ρ)) : ℚ)

/-- `Δ_ρ(x, x') = η_ρ(x, x') - η_{ρ-1}(x, x')`, the term of grade `ρ ∈ [b]`. -/
noncomputable def delta (t : EqTest) (ρ : ℕ) : ℚ := eta t.b t.x t.x' ρ - eta t.b t.x t.x' (ρ - 1)

/-- The truncation of one term at grade `R`: every test replaced by the sum of its terms, keeping
the products `Π_i Δ_{ρ_i}` with `ρ_i ∈ [b_i]` and `ρ_1 + ⋯ + ρ_{M_t} ≤ R`. -/
noncomputable def EqTerm.trunc (T : EqTerm) (R : ℕ) : ℚ :=
  T.c * ∑ ρ ∈ (Fintype.piFinset fun i : Fin T.tests.length => Finset.Icc 1 (T.tests.get i).b).filter
      (fun ρ => ∑ i, ρ i ≤ R),
    ∏ i, delta (T.tests.get i) (ρ i)

/-- The truncation `𝒮_R`. -/
noncomputable def trunc (S : EqSum) (R : ℕ) : ℚ := (S.map fun T => T.trunc R).sum

end Truncation

/-- **lem:truncation** (truncated equality tests, Tandon). Tier **M**. Does not depend on
`TandonHyp`.

Paper: "Let `H_1, M ≥ 0` be integers, and let `𝒮` be a sum as above with `‖𝒮‖₁ ≤ 2^{H_1}` and at
most `M` tests in every term. Then `|𝒮 - 𝒮_R| ≤ 1/16` for `R = 2(H_1 + 4M + 4)` and all values of
the words `x_{t,i}` and `x'_{t,i}`."

Formal: a sum is a list of terms, each a rational coefficient and a list of tests of words of
length `b ≥ 1`; "all values of the words" is the quantification over all such sums.

Deviations: none. -/
def LemTruncation : Prop :=
  ∀ (H1 M : ℕ) (S : Truncation.EqSum), Truncation.norm1 S ≤ 2 ^ H1 →
    (∀ T ∈ S, T.tests.length ≤ M) →
    |Truncation.value S - Truncation.trunc S (2 * (H1 + 4 * M + 4))| ≤ 1 / 16

/-! ## lem:network -/

/-- The structure of an instance with Boolean variables: `nX` variables and a list of scopes. -/
structure BoolShape where
  /-- Number of variables. -/
  nX : ℕ
  /-- The scopes of the constraints. -/
  scopes : List (Finset (Fin nX))

/-- The number of scopes that contain `x`. -/
def BoolShape.occ (σ : BoolShape) (x : Fin σ.nX) : ℕ := (σ.scopes.filter fun U => x ∈ U).length

/-- The Boolean Ring CSP problem as a ring problem: oracle = constraint values. -/
def boolShapeProblem : RingProblem where
  Struct := BoolShape
  Q σ := Σ i : Fin σ.scopes.length, (↥(σ.scopes.get i) → Bool)
  spec σ _ _ h := ∑ φ : Fin σ.nX → Bool, ∏ i : Fin σ.scopes.length, h ⟨i, fun x => φ x⟩

/-- The instances of lem:network for given `s, d, p`: at most `s` variables, each in at most two
scopes, at most `p` constraints, each on at most `d` variables. -/
def NetFamily (s d p : ℕ) : Set BoolShape :=
  {σ | σ.nX ≤ s ∧ (∀ x, σ.occ x ≤ 2) ∧ σ.scopes.length ≤ p ∧ ∀ U ∈ σ.scopes, U.card ≤ d}

/-- The exponent `s / √log₂(2 + s/d)` of lem:network. -/
noncomputable def netExp (s d : ℕ) : ℝ := (s : ℝ) / Real.sqrt (Real.logb 2 (2 + (s : ℝ) / d))

/-- **lem:network**, operation form. Tier **O**. Does not depend on `TandonHyp`.

Paper (statement in time, see `LemNetworkTime`); its proof: "The variables in no scope and the
constraints with empty scope give the factors `2` and their values … The rest has total width at
most `2s` and largest constraint width at most `d`, so thm:engine … takes
`2^{O(s/√log(2+s/d))}` operations".

Formal: one constant `c > 0` such that for all `s, d ≥ 1` and `p ≥ s`, every instance of
`NetFamily s d p` has a straight-line program with at most `c (2^{c s/√log₂(2+s/d)} + p)`
instructions computing `Z` over every commutative ring (hence over `ℤ/2^Kℤ`) from the constraint
values.

Deviation. This is the operation content of the paper's proof (DESIGN.md §2.4, tier O), over
every ring, not the paper's statement, which is the running-time statement `LemNetworkTime`; the
term `p` pays for the constraints with empty scope. -/
def LemNetworkOps : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ s d p : ℕ, 1 ≤ s → 1 ≤ d → s ≤ p →
    slp.Within boolShapeProblem (NetFamily s d p)
      (fun _ => c * ((2 : ℝ) ^ (c * netExp s d) + p))

/-- Inputs of lem:network in the time model (finite inputs, DESIGN.md §2.3): descriptions are
binary words `x ∈ dom`, with the parameters `s, d, K, β, p` of the lemma, the instance structure
`σ x` and the constraint values in `ℤ/2^{K x}ℤ` as functions of the word. The functions are
arbitrary; `LemNetworkTime` requires the skeleton `(K x, σ x)` and the values to be computable
from `x` within the stated time. -/
structure NetDescs where
  /-- The descriptions in the family (a promise: algorithms need only be correct on `dom`). -/
  dom : Set Word
  /-- Parameters `s, d, K, p` and `β`. -/
  s : Word → ℕ
  /-- Scope size bound. -/
  d : Word → ℕ
  /-- The modulus is `2^K`. -/
  K : Word → ℕ
  /-- Bound on constraints and description length. -/
  p : Word → ℕ
  /-- Exponent of the evaluation time. -/
  β : Word → ℝ
  /-- The structure of the described instance. -/
  σ : Word → BoolShape
  /-- The constraint values. -/
  val : (x : Word) → boolShapeProblem.Q (σ x) → ZMod (2 ^ K x)

namespace NetDescs

variable (D : NetDescs)

/-- The hypotheses of lem:network on every description (space hypotheses out of scope); the
length of the description is `|x|`. -/
def Valid : Prop :=
  ∀ x ∈ D.dom, 1 ≤ D.s x ∧ 1 ≤ D.d x ∧ 0 ≤ D.β x ∧ max (D.s x) (D.K x) ≤ D.p x ∧
    D.σ x ∈ NetFamily (D.s x) (D.d x) (D.p x) ∧ x.length ≤ D.p x

/-- The skeleton of a description: the modulus exponent `K` and the structure (number of
variables and the list of scopes), which the algorithm must be able to read off. -/
def skelProblem : Problem := descProblem fun x => (D.K x, D.σ x)

/-- Evaluating a constraint value from the description. -/
def evalProblem : Problem where
  Inp := Σ x : Word, boolShapeProblem.Q (D.σ x)
  Out := ℕ
  spec q := (D.val q.1 q.2).val
  size q := q.1.length + Nat.size q.2.1 + (D.σ q.1).nX

/-- Computing `Z(𝓘) ∈ ℤ/2^Kℤ` (output as its representative in `{0, …, 2^K - 1}`). -/
def zProblem : Problem :=
  descProblem fun x => (boolShapeProblem.spec (D.σ x) (ZMod (2 ^ D.K x)) (D.val x)).val

end NetDescs

/-- **lem:network** (Boolean variables in two scopes). Tier **T** (stated, not to be proved in this
model). Does not depend on `TandonHyp`.

Paper: "Let `s, d ≥ 1`, `K, β ≥ 0` and `p ≥ max{s, K}`. Let `𝓘` be an instance of Ring CSP over
`ℤ/2^Kℤ` with at most `s` variables, each with domain `{0,1}` and in at most two scopes, and at
most `p` constraints, each on at most `d` variables, given by a description of length at most `p`
from which every constraint value is computed in time `2^β poly(p)` and space `poly(p)`. Then
`Z(𝓘)` can be computed in time `2^{β+O(s/√log(2+s/d))} poly(p)` and space `poly(p)`."

Formal: an absolute constant `c₀`; for every degree `a` of the evaluation polynomial a degree `a'`;
for every family of descriptions (binary words) meeting the hypotheses, if the skeleton (`K` and the
scopes) and the constraint values are computable in time `2^β a (p+1)^a`, then `Z` is computable in
time `2^{β + c₀ s/√log₂(2+s/d)} a' (p+1)^{a'}`.

Deviations. (a) Space clauses out of scope. (b) The parameters are functions of the input (part of
the description), so one algorithm serves all parameter values. (c) The constraint evaluator is a
hypothesis on the time model (an algorithm for `evalProblem`), not a subroutine passed explicitly.
(d) Finite inputs (DESIGN.md §2.3): a description is a binary word, and the instance it describes
must be readable from it: the skeleton (`K` and the scopes) is computable within the evaluation
bound `2^β a (p+1)^a` (the paper's proof reads the scopes, and "every other operation [takes] time
`poly(p)`"; allowing `2^β` here only weakens the hypothesis). Without it the structure could be an
uncomputable function of the description and the statement would fail in every honest model. -/
def LemNetworkTime (M : TimeModel) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ a : ℕ, ∃ a' : ℕ, ∀ D : NetDescs, D.Valid →
    M.Within D.skelProblem D.dom
      (fun x => (2 : ℝ) ^ D.β x * (a * ((D.p x : ℝ) + 1) ^ a)) →
    M.Within D.evalProblem {q | q.1 ∈ D.dom}
      (fun q => (2 : ℝ) ^ D.β q.1 * (a * ((D.p q.1 : ℝ) + 1) ^ a)) →
    M.Within D.zProblem D.dom
      (fun x => (2 : ℝ) ^ (D.β x + c₀ * netExp (D.s x) (D.d x)) * (a' * ((D.p x : ℝ) + 1) ^ a'))

/-! ## lem:sparsification -/

namespace Sparsification

/-- A literal over `Fin N`: `(x, true)` is `x`, `(x, false)` is `¬x`. -/
abbrev Lit (N : ℕ) := Fin N × Bool

/-- A CNF over `Fin N`: a finite set of disjunctions, each a set of literals (paper's convention). -/
abbrev CNF (N : ℕ) := Finset (Finset (Lit N))

/-- A `k`-CNF: every disjunction has at most `k` literals. -/
def IsKCNF {N : ℕ} (k : ℕ) (F : CNF N) : Prop := ∀ D ∈ F, D.card ≤ k

/-- `φ` satisfies `F`: it makes a literal of every disjunction true. -/
def Sat {N : ℕ} (F : CNF N) (φ : Fin N → Bool) : Prop := ∀ D ∈ F, ∃ l ∈ D, φ l.1 = l.2

instance {N : ℕ} (F : CNF N) (φ : Fin N → Bool) : Decidable (Sat F φ) := by
  unfold Sat; infer_instance

/-- The number of disjunctions of `F` in which `x` occurs (as `x` or `¬x`). -/
def occ {N : ℕ} (F : CNF N) (x : Fin N) : ℕ :=
  (F.filter fun D => (x, true) ∈ D ∨ (x, false) ∈ D).card

/-- The number of literal occurrences of `F`: the total number of literals in its disjunctions. -/
def litOcc {N : ℕ} (F : CNF N) : ℕ := ∑ D ∈ F, D.card

/-- The mathematical properties (i)–(iii) of lem:sparsification for a given algorithm, described by
its output map `list` (`list N σ F` is the list `F_1, …, F_r` that the algorithm outputs on `F` and
`σ`, in order and with multiplicity) and the number `B σ`:
* `B σ ≤ c (σ^{-1} log₂(2/σ))^{k-1}` (the `O_k` of (iii));
* every listed formula is a `k`-CNF;
* every assignment satisfies `F` iff it satisfies some listed formula, and satisfies no two of
  them (i), stated as: the number of positions of the list it satisfies is `1` if it satisfies
  `F`, else `0`;
* `r ≤ 2^{σN+k}` (the count of (ii));
* every listed formula has at most `B σ · N` literal occurrences (iii). -/
def Spec (k c : ℕ) (B : ℚ → ℕ) (list : (N : ℕ) → ℚ → CNF N → List (CNF N)) : Prop :=
  (∀ σ : ℚ, 0 < σ → σ ≤ 1 →
    (B σ : ℝ) ≤ c * ((σ : ℝ)⁻¹ * Real.logb 2 (2 / (σ : ℝ))) ^ (k - 1)) ∧
  ∀ (N : ℕ) (F : CNF N) (σ : ℚ), IsKCNF k F → 0 < σ → σ ≤ 1 →
    (∀ G ∈ list N σ F, IsKCNF k G) ∧
    (∀ φ : Fin N → Bool,
      (list N σ F).countP (fun G => decide (Sat G φ)) = if Sat F φ then 1 else 0) ∧
    ((list N σ F).length : ℝ) ≤ (2 : ℝ) ^ ((σ : ℝ) * N + k) ∧
    (∀ G ∈ list N σ F, litOcc G ≤ B σ * N)

/-- A binary length of a CNF over `Fin N`. -/
def cnfSize {N : ℕ} (F : CNF N) : ℕ := N + 1 + ∑ D ∈ F, (D.card * (Nat.size N + 2) + 1)

/-- Listing: input `σ` and `F`, output the list `list N σ F`. -/
def listProblem (list : (N : ℕ) → ℚ → CNF N → List (CNF N)) : Problem where
  Inp := ℚ × Σ N, CNF N
  Out := List (Σ N, CNF N)
  spec q := (list q.2.1 q.1 q.2.2).map fun G => ⟨q.2.1, G⟩
  size q := ratBits q.1 + cnfSize q.2.2

/-- The time clause of (ii) of lem:sparsification in the time model: the whole list is output in
time `2^{σN} c (N + 2 + bits(σ))^c` on `k`-CNFs and `0 < σ ≤ 1`. -/
def Time (M : TimeModel) (k c : ℕ) (list : (N : ℕ) → ℚ → CNF N → List (CNF N)) : Prop :=
  M.Within (listProblem list) {q : ℚ × Σ N, CNF N | 0 < q.1 ∧ q.1 ≤ 1 ∧ IsKCNF k q.2.2}
    (fun q => (2 : ℝ) ^ ((q.1 : ℝ) * q.2.1) * (c * ((q.2.1 : ℝ) + 2 + ratBits q.1) ^ c))

end Sparsification

/-- **lem:sparsification** (disjoint sparsification, imported from Gaspers2026RingCSP, arXiv v1,
Sec. 7.2), mathematical part: (i), (iii) and the count `r ≤ 2^{σN+k}` of (ii). Tier **M**. Does
not depend on `TandonHyp`.

Paper: "Let `k ≥ 2` be fixed. A deterministic algorithm, given a `k`-CNF
`F` over a set `X` of `N` Boolean variables and a real `σ` with `0 < σ ≤ 1`, lists `k`-CNFs
`F_1, …, F_r` over `X`, one at a time, with the following properties. (i) An assignment of `X`
satisfies `F` exactly if it satisfies some `F_l`, and it satisfies no two of them. (ii)
`r ≤ 2^{σN+k}`, and the algorithm runs in time `2^{σN}(N+2)^{O_k(1)}` and in space
`(N+2)^{O_k(1)}`. (iii) Every `F_l` has at most `B_σ N` literal occurrences, that is, its
disjunctions have at most `B_σ N` literals in total, for a number
`B_σ = O_k((σ^{-1} log(2/σ))^{k-1})`."

Formal: for every `k ≥ 2` there are a constant `c`, a map `B` and a listing map `list` with
`Sparsification.Spec k c B list`. The list is counted with multiplicity, so "no two of them" also
excludes a formula listed twice.

Deviations. (a) Without the time clause the existence of `list` is non-uniform (any function); the
uniform claim is `LemSparsification`. (b) `σ` is rational (an input of the algorithm); the
paper's real `σ` is used only at rational values (`σ = 1/s` in thm:components-clauses). (c) `B_σ`
is a natural number; this is harmless, as `σ^{-1} log₂(2/σ) ≥ 1` for `0 < σ ≤ 1`, so rounding up
changes only the constant `c`. (d) `X = Fin N`; disjunctions are sets of literals as in the paper
(so a disjunction contains no repeated literal, and it may contain both `x` and `¬x`).
(e) Changed 2026-12-29 after the owner's restatement of the lemma:
the earlier statement (OpenAI2026ETH, Lem. 6.3: a tree of `k`-CNFs, per-variable occurrence bound
`B_σ`) is replaced; this statement needs new reviews.

G1 port check (`../../refutation/anc/External/FormalMathEth/proof/sparsification`): the
proved `SparsificationLemma.StepSparsify.sparsABC` lists at most `2^{εn}` `k`-CNFs (`k ≥ 3`) with
(i) and every variable in at most `2 (8k/ε)^{3k} + 2` clauses of every output, so at most
`k (2 (8k/ε)^{3k} + 2) N` literal occurrences: (iii) with the weaker exponent `3k` in place of
`k - 1` and without the `log(2/σ)` form. It is not a proof of this statement; the exponent
`k - 1` is what gives `ψ_k` in thm:components-clauses. -/
def LemSparsificationM : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ (c : ℕ) (B : ℚ → ℕ) (list : (N : ℕ) → ℚ → Sparsification.CNF N → List (Sparsification.CNF N)),
    Sparsification.Spec k c B list

/-- **lem:sparsification**, full statement: `LemSparsificationM` together with the time clause of
(ii). Tier **M + T** (the T part is stated, not to be proved in this model). Does not depend on
`TandonHyp`.

Formal: `LemSparsificationM` with the same listing map computed within time
`2^{σN} c (N + 2 + bits(σ))^c`.

Deviations. (a) Time is counted in steps of the abstract time model. (b) The space clause
`(N+2)^{O_k(1)}` and "one at a time" are out of scope (DESIGN.md §2.6); the time bound is for
the whole list. (c) The bound has the binary length `bits(σ)` of `σ` in the polynomial factor:
the paper's `σ` is real and its reading cost is not part of the paper's bound; an algorithm must
read its rational input. -/
def LemSparsification (M : TimeModel) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ (c : ℕ) (B : ℚ → ℕ) (list : (N : ℕ) → ℚ → Sparsification.CNF N → List (Sparsification.CNF N)),
    Sparsification.Spec k c B list ∧ Sparsification.Time M k c list

/-! ## lem:polynomial-values -/

/-- Apply a map to the values of an order-invariant constraint (invariance is kept). -/
def OrderConstraint.map {n : ℕ} {R R' : Type} (g : R → R') (c : OrderConstraint n R) :
    OrderConstraint n R' :=
  ⟨c.scope, fun a => g (c.f a), fun a a' h => by simp only [c.inv a a' h]⟩

/-- Apply a map to the values of all further constraints of an instance. -/
def OrderInst.map {R R' : Type} (g : R → R') (I : OrderInst R) : OrderInst R' :=
  ⟨I.n0, I.lo, I.hi, I.cmp, I.further.map (OrderConstraint.map g)⟩

/-- The encoding length of `OrderInst.encLen`, with a given bit length for constraint values. -/
def OrderInst.encLenBy {R : Type} (bits : R → ℕ) (I : OrderInst R) : ℕ :=
  I.n0 + (∑ x, (Nat.size (I.lo x) + Nat.size (I.hi x))) + I.m0 * (Nat.size I.n0 + 2) +
    (I.further.map fun (c : OrderConstraint I.n0 R) => c.scope.card * (Nat.size I.n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope => Finset.Icc (I.lo x : ℤ) (I.hi x)),
        bits (c.f a)).sum

/-- Binary length of a polynomial over `ℚ`: its coefficients `0, …, deg`. -/
def polyBits (p : ℚ[X]) : ℕ := ∑ i ∈ Finset.range (p.natDegree + 1), ratBits (p.coeff i)

/-- The values of the further constraints on the boxes of their scopes have degree at most `D`. -/
def OrderInst.DegBound (D : ℕ) (I : OrderInst ℚ[X]) : Prop :=
  ∀ c ∈ I.further, ∀ a ∈ Fintype.piFinset (fun x : ↥c.scope => Finset.Icc (I.lo x : ℤ) (I.hi x)),
    (c.f a).natDegree ≤ D

namespace PolyValues

/-- `d = r n0^C`, the degree bound of `Z(𝓘)` in the proof. -/
def deg (C : ℕ) (I : OrderInst ℚ[X]) : ℕ := I.r * I.n0 ^ C

/-- **The instance `𝓘_t`** of the proof: `t` substituted for `z` in every constraint value. -/
noncomputable def point (I : OrderInst ℚ[X]) (t : ℕ) : OrderInst ℚ :=
  OrderInst.map (Polynomial.eval (t : ℚ)) I

/-- **The post-processing**: Lagrange interpolation of the values `Z(𝓘_t)` at the nodes
`t = 0, …, d`. -/
noncomputable def interp (C : ℕ) (I : OrderInst ℚ[X]) : ℚ[X] :=
  Lagrange.interpolate (Finset.range (deg C I + 1)) (fun t : ℕ => (t : ℚ)) (fun t => (point I t).Z)

/-- The output format of a polynomial: its coefficients for the exponents `0, …, deg`. -/
noncomputable def coeffList (p : ℚ[X]) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff

/-- The problem of lem:polynomial-values: given the instance over `ℚ[z]`, output `Z(𝓘)`. -/
noncomputable def problem : Problem where
  Inp := OrderInst ℚ[X]
  Out := List ℚ
  spec I := coeffList I.Z
  size := OrderInst.encLenBy polyBits

end PolyValues

/-- **lem:polynomial-values**, reduction. Tier **R**. Does not depend on `TandonHyp` (it is the
part of the proof that does not call thm:tandon).

Paper's proof: "`Z(𝓘)` has degree at most `d = r n0^C` … For `t ∈ {0, …, d}`, let `𝓘_t` be the
instance over `ℚ` obtained by substituting `t` for `z` in every constraint value. Its constraints
are order-invariant, its values have binary encodings of length `n0^{O(1)}`, and `Z(𝓘_t)` is the
value of `Z(𝓘)` at `z = t`. By thm:tandon, these `d+1` values are computed within the stated
bounds, and `Z(𝓘)` is obtained from them by Lagrange interpolation."

Formal: for fixed `B, C ≥ 1` and encoding exponent `c` there is `c'` (encoding exponent of the
calls) and `K₀` such that every instance of the class satisfies: `Z(𝓘)` is the Lagrange
interpolation of the `Z(𝓘_t)`; every `𝓘_t` (`t ≤ d`) is in the class of thm:tandon with encoding
length `≤ n0^{c'}` and `Z(𝓘_t) = Z(𝓘)(t)`; the number of calls `d + 1` satisfies `d ≤ n0^{c'}` and
`log₂(d+1) ≤ K₀ (τ(n0+m0+r) + 1) ≤ K₀(τ̂(n0+r)+1)`-type bounds for both exponents (so `d+1`
calls of cost `2^{K(E+1)}` cost `2^{(K+K₀)(E+1)}`).

Deviations. (a) The degree bound is required only on the boxes of the scopes (the values that
matter). (b) The time of the substitution and of the interpolation (polynomial) is not covered (R
tier). -/
def LemPolynomialValuesR : Prop :=
  ∀ B C c : ℕ, 1 ≤ B → 1 ≤ C → ∃ (c' : ℕ) (K₀ : ℝ), 0 < K₀ ∧
    ∀ I : OrderInst ℚ[X], I.InClass B C → OrderInst.DegBound (I.n0 ^ C) I →
      OrderInst.encLenBy polyBits I ≤ I.n0 ^ c →
      I.Z = PolyValues.interp C I ∧
      (∀ t ≤ PolyValues.deg C I,
        (PolyValues.point I t).InClass B C ∧ (PolyValues.point I t).encLen ≤ I.n0 ^ c' ∧
        (PolyValues.point I t).n0 = I.n0 ∧ (PolyValues.point I t).m0 = I.m0 ∧
        (PolyValues.point I t).r = I.r ∧
        (PolyValues.point I t).Z = I.Z.eval (t : ℚ)) ∧
      PolyValues.deg C I ≤ I.n0 ^ c' ∧
      Real.logb 2 (PolyValues.deg C I + 1) ≤ K₀ * (tauHat (I.n0 + I.r) + 1) ∧
      Real.logb 2 (PolyValues.deg C I + 1) ≤ K₀ * (tau (I.n0 + I.m0 + I.r) + 1)

/-- **lem:polynomial-values**. Tier **T** (stated, not to be proved in this model). **Depends on
`TandonHyp`** (taken as a hypothesis).

Paper: "Let `B ≥ 1` and `C ≥ 1` be fixed. Let `𝓘` be an instance of Ring CSP over `ℚ[z]` as in
thm:tandon, except that the values of its `r` further constraints are polynomials in `z` of degree
at most `n0^C`. If `𝓘` has a binary encoding of length `n0^{O(1)}`, then `Z(𝓘) ∈ ℚ[z]` can be
computed in polynomial space, in time `2^{O(τ̂(n0+r))}` and in time `2^{O(τ(n0+m0+r))}`."

Formal: `TandonHyp M →` for all `B, C ≥ 1` and `c`, both time bounds for `PolyValues.problem`
(output: the coefficient list) on the canonical instances of the class with degree bound `n0^C`
and `encLenBy polyBits ≤ n0^c`.

Deviations. (a) Space out of scope. (b) Degree bound on the boxes only (as in the R statement).
(c) Encoding `encLenBy polyBits` (the encoding of `thm:tandon` with polynomial values written as
coefficient lists). (d) Finite inputs (DESIGN.md §2.3): instances are canonical
(`OrderInst.Canonical`, values `0` at order types not realised in the box), so that an instance is
determined by its encoding; `OrderInst.canon` gives every instance a canonical version with the
same encoding and `Z`, so nothing is lost. -/
def LemPolynomialValues (M : TimeModel) : Prop :=
  TandonHyp M → ∀ B C c : ℕ, 1 ≤ B → 1 ≤ C →
    let F : Set (OrderInst ℚ[X]) :=
      {I | I.Canonical ∧ I.InClass B C ∧ OrderInst.DegBound (I.n0 ^ C) I ∧
        OrderInst.encLenBy polyBits I ≤ I.n0 ^ c}
    M.WithinExp PolyValues.problem F (fun I => tauHat (I.n0 + I.r)) ∧
    M.WithinExp PolyValues.problem F (fun I => tau (I.n0 + I.m0 + I.r))

/-! ## Sanity obligation of the design (DESIGN.md §2.3) -/

/-- The straight-line reading of running time is vacuous: every integer function with
`|f x| < 2^{b x}` is computed with `O(b x + 1)` ring operations by binary expansion. Recorded as an
obligation so that reviewers see why `TimeModel` has no straight-line instance. -/
def SlpIntWithinTrivial : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (α : Type) (f : α → ℤ) (b : α → ℕ), (∀ x, |f x| < 2 ^ b x) →
    SlpIntWithin f Set.univ (fun x => K * ((b x : ℝ) + 1))

end PaperII.Batch1
