/-
Ring CSP paper, Lean specification of three remarks (statements only, no proofs).

## `rem:negative-costs`

What the paper says. "Negative exponents of absolute value at most `W` are removed by multiplying
every constraint function by `(t_1⋯t_s)^W`, which multiplies the partition function of an instance
with `m` constraints by `(t_1⋯t_s)^{mW}`." It is used with `cor:genfun`: the instances with
Laurent-polynomial constraint values (Scott and Sorkin's polynomially bounded instances), and
costs and weights in `{−W, …, W}` (`sec:weighted-problems`: "or in `{−W, …, W}` after the shift of
`rem:negative-costs`").

What is stated.
* `RemNegCostsShift`: the identity `Z(u·f) = u^m Z(f)` over every commutative ring, for every `u`.
* `RemNegCostsLaurent`: over the Laurent ring `ℤ[t_1^{±1}, …, t_s^{±1}]` (`MvLaurent s`), for
  constraint values whose exponents are all `≥ −W`, the polynomials `shiftUp W (g c y)` satisfy
  `shiftUp W q = (t_1⋯t_s)^W q` (in the Laurent ring), and `Z` of the shifted instance is
  `(t_1⋯t_s)^{mW} Z(g)`.
* `RemNegCostsGenfun`: `cor:genfun`(`it:genfun-poly`) for Laurent constraint values with exponents in
  `{−W, …, W}` and coefficients of absolute value at most `2^W`, in the model of
  `RingCSPSpecGroup2.CorGenfun` (straight-line programs; the reduction over the truncated ring), with
  `2W` in place of `W`: the program run on the shifted values recovers `Z(g)` as
  `(t_1⋯t_s)^{−mW} P`.
* `RemNegCostsGenfunBit`: the same with bit costs, in the model of `RingCSPSpecProg.CorGenfunBit` at
  `2W`: a straight-line program over `ℤ/2^N` (`N = genN S s (2W)`) whose oracle reads the
  coefficients of the shifted values, with the charges of `CorGenfunBit` ((`N+1)^2` per
  multiplication, `N + 1` per other query), such that the decoded output table `Q` satisfies
  `Z(g) = (t_1⋯t_s)^{−mW} Q`, at a cost of at most
  `2^{c L/√log₂(2 + L/B)} (L + W + 2)^{c s}`.
* `CorSignedCountsLogW`, `CorSignedMinMaxLogW`: `cor:genfun`(`it:genfun-costs`) for costs in
  `{−W, …, W} ∪ {∞}`: the number of feasible assignments of each cost `a ∈ {−mW, …, mW}`, and the
  least and largest cost of a feasible assignment, in the register model of
  `RingCSPSpecSpaceLogW.CorGenfunCostsLogW` and `RingCSPSpecSpaceLogW2.CorGenfunMinMaxLogW` (the only
  proved statements of `it:genfun-costs`), with the same time and space bounds in `L` and `W`.

Model and deviations (negative costs).
1. Laurent polynomials are `AddMonoidAlgebra ℤ (Fin s →₀ ℤ)`, polynomials map in by
   `toLaurent`. "Negative exponents of absolute value at most `W`": every exponent of every
   monomial of the support is `≥ −W`.
2. In `CorSignedCountsLogW` and `CorSignedMinMaxLogW` the oracle answers the shifted constraint
   values `y_p^{b+W}` (`costOracleG` of `shiftCosts`), the paper's construction, and the ring is
   that of the unsigned statements for the cost bound `2W` (`β = costBeta S (2W)`); the min/max
   labels of the runs are shifted costs, and the answer is the label minus `mW`. Deviation: the
   paper charges the program for the multiplication by `t^W` (the shift of every constraint
   value), whereas here the oracle already answers `y_p^{b+W}`, so that multiplication is not
   charged. The same holds in `RemNegCostsLaurent`, `RemNegCostsGenfun` and
   `RemNegCostsGenfunBit`, where the shifted values `shiftUp W (g c y)` are the input: forming
   them from `g` is not charged. The charge is in any case `m` ring multiplications (or, in the
   bit model, `m (W+1)^s` coefficient shifts), well inside the stated bounds, but it is not part
   of what is proved.
3. As in the unsigned statements: register model, deviations 1–5 of `RingCSPSpecSpaceLogW`; `W ≥ 1`.
4. `RemNegCostsGenfun` is a unit-cost statement: it asserts the recovery (the shifted partition
   function lies in the recovery box, and the program's output over the truncated ring determines
   `Z(g)`) and the length of the program, and charges nothing for the arithmetic on the
   coefficients. The bit-cost form is `RemNegCostsGenfunBit`; the two are stated separately
   because `CorGenfun` and `CorGenfunBit` are separate statements of the project.
5. `LBounded W` is the Laurent analogue of the paper's "`W`-bounded" (the definition just before
   `cor:genfun`: degree at most `W` in each indeterminate, coefficients of absolute value at most
   `2^W`). Both the exponent window `{−W, …, W}` and the coefficient bound `2^W` come from there
   and not from `rem:negative-costs`, which bounds only the negative exponents; `NegExpLe` is the
   hypothesis of `rem:negative-costs` proper (`RemNegCostsShift`, `RemNegCostsLaurent`). After
   the shift the values are `2W`-bounded (degree at most `2W`, coefficients at most
   `2^W ≤ 2^{2W}`), which is why the `cor:genfun` statements are instantiated at `2W`.
6. Under `SCostsLe S W cost` every feasible assignment has signed cost in `{−mW, …, mW}`, so
   `sCostCount S cost a = 0` outside that window and the counts asserted by `CorSignedCountsLogW`
   are all the nonzero ones. This is arithmetic (a sum of `m` terms in `{−W, …, W}`) and is not
   stated separately.

## `rem:sum-squares`

What the paper says. If `C ≥ 1` is such that `thm:sum-squares`(`it:sos-poly`) reads
`M ≤ C N^{√2}(log N + 2)^{1+2√2}` for every `λ ≥ 1`, then `σ_ℂ(N) ≤ N^{√2+ε(N)}` for every
`N = 2^λ`, `λ ≥ 1`, with `ε(N) = ((1+2√2) log(log N + 2) + log(2C))/log N =
(1+2√2) log log N/log N + O(1/log N)`. Over a field `F`, `β_F(N)` (least number of products `ff'`
of bilinear forms over `F` summing to `(Σ X_x²)(Σ Y_y²)`) is at most `M`; `σ_F(N) ≤ p β_F(N) ≤ pM`
over every field of odd characteristic `p`; `σ_F(N) ≤ 2M` over every field of characteristic `≠ 2`
containing `√−1`; in characteristic two `(Σ X_x²)(Σ Y_y²) = ((Σ X_x)(Σ Y_y))²` is a single square.
(The comparison with Siemaszko's and Hrubeš's results is not a formal claim about this paper's
objects and is not stated.)

What is stated. `sigmaF K N` and `betaF K N` (`sInf` of the sizes of representations, as the
paper's "least number"), `epsSos C λ`, and: `RemSosConstant` (a `C ≥ 1` as in the remark exists),
`RemSosComplexEps`, `RemSosEpsAsymp`, `RemSosBeta`, `RemSosSigmaOdd`, `RemSosSqrtNegOne`,
`RemSosCharTwo`, `SosAttained`, and the packaged `RemSumSquares`.

Model and deviations (sums of squares).
1. `log` is `log₂`, `log N = λ` for `N = 2^λ` (as `RingCSPSpecSumSquares3`). The `O(1/log N)` of the
   asymptotic form is an explicit `K/λ` with `K` depending on `C` only.
2. "M" is the count `r` of an integer identity (`RingCSPSpecA3.SosIdentity`), as in
   `RingCSPSpecSumSquares3`. Fields are of type `Type`; "odd characteristic `p`" is `CharP K p`,
   `p` prime, `p ≠ 2`.
3. `sigmaF` and `betaF` are `sInf` of the sets of sizes of representations. `SosAttained` says
   that both sets are nonempty, so that the `sInf`s are attained and `sigmaF`/`betaF` are the
   paper's "least number" rather than an infimum of a possibly empty set (where `sInf` would be
   `0` and the bounds vacuous).

## `rem:bond-two`

What the paper says. A parity, a clause and the functions "exactly one" and "at most one" of
Boolean variables have bond dimension `2`; so does the function with value `t^a` on the
satisfying assignments of a clause and `1` on the others (`t ∈ R`, `a ≥ 0`); a function that
depends only on the smaller of `h ≥ 1` and the number of ones has bond dimension at most `h + 1`.

What is stated. `HasBondDim R r χ f`: `f` on `r ≥ 1` ordered Boolean variables is
`Σ_ℓ Π_i H_i(ℓ_i, y_i, ℓ_{i+1})` with outer bonds of size `1` and inner bonds of size `χ`: the
matrix-product notion of `RingCSPSpecGroup2.MPSShape` (`bond`, `constraintFn`) for one constraint, with
the same bond sizes (`bnd` is `MPSShape.bond`). `MPSRealise`: factors of this form for every
constraint of an `MPSShape` with `p = χ` are the factors `h` of `MPSShape.constraintFn` (so
`HasBondDim` is the notion used by `RingCSPSpecGroup2.CorStructured`). `HasBondDimMono`: bond dimension
is monotone in `χ`. `RemBondTwo`: the six claims, over every commutative ring. "At most `h + 1`"
is stated as `HasBondDim … (h + 1)` and read as "at most" through `HasBondDimMono`.

Model and deviations (bond dimension).
1. Boolean values are `Fin 2`; a clause on the `r` (distinct) variables is given by signs
   `s : Fin r → Fin 2`, its literal `i` being satisfied iff `y_i = s_i`. A parity constraint is
   `[Σ y_i ≡ b (mod 2)]` for a given `b`. The values are `1` and `0` in `R`.
2. `r ≥ 1` (the paper's matrix-product form is defined for `r ≥ 1`).
3. `MPSRealise` is a sanity lemma, not evidence for the notion: it holds by `rfl` (see `Final`),
   because `MPSShape.constraintFn` is defined by exactly this sum over the bonds. It records that
   `HasBondDim` is the notion of `RingCSPSpecGroup2.CorStructured` with `p = χ`, so that `RemBondTwo`
   feeds that corollary; it says nothing about whether the notion is the paper's.
4. `parityFn` is the `0/1` indicator of `Σ y_i ≡ b (mod 2)`, the constraint function of a parity
   constraint, which is what `rem:bond-two` is about (the remark is used for the clauses and
   parities of `cor:linear-constraints` and `cor:parity-isolation`). The `±1` form
   `(−1)^{Σ y_i}` is not stated: it is the product of the one-variable factors `(−1)^{y_i}` and
   so has bond dimension `1`, which is not the claim of the remark.

Out of scope (not stated here). Corrected after the freeze (comment only, no statement changed;
see `PROGRESS.md`, Stage 26).
* The shift in the text after `cor:linear-constraints` ("for negative coefficients, shift by
  `Σ_i |a_{j,i}|`"): `cor:linear-constraints` itself is in `RingCSPSpecCosts` and `RingCSPSpecWRate`, with
  coefficients in `{0, …, W}`. The shift is not stated for its objects; `RemNegCostsLaurent` with
  one common shift `W = max_{j,i} |a_{j,i}|` per constraint covers it up to the degree bound
  (`shiftUp` and `tPow` shift all indeterminates by the same `W`).
* The rows of `tab:weighted` with weights in `{−W, …, W}`: the rows are Lean-proved with weights
  in `{0, …, W}` (`RingCSPSpecSpaceLogW2`, `RingCSPSpecSpaceLogW3`, `RingCSPSpecSpaceLogW4`); signed costs are
  stated generically in `CorSignedCountsLogW` and `CorSignedMinMaxLogW`, not row by row.
* The remark after `rem:negative-costs` about coefficients in an arbitrary ring
  ("`thm:rcsp-sqrt` applies over the truncated polynomial ring directly and counts operations"),
  and the statement that `cor:genfun` does not cover Scott and Sorkin's pruned instances: the
  first is a pointer to `thm:rcsp-sqrt` over another ring, the second a negative statement about
  the algorithms of `thm:rcsp`/`thm:rcsp-sqrt` (that they subtract), and neither is stated.
-/
module

public import RingCSP.SpecGroup2
public import RingCSP.SpecProg
public import RingCSP.SpecA3
public import RingCSP.SpecSumSquares3
public import RingCSP.SpecSpaceLogW2

@[expose] public section

namespace RingCSPSpecLastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2

/-! ## `rem:negative-costs` -/

/-- The shift identity: multiplying every constraint value by `u` multiplies `Z` by `u^m`. -/
def RemNegCostsShift : Prop :=
  ∀ (S : Shape) (R : Type) [CommRing R] (u : R) (f : Fns S R),
    partitionFn S R (fun c y => u * f c y) = u ^ S.m * partitionFn S R f

/-- Laurent polynomials `ℤ[t_1^{±1}, …, t_s^{±1}]`. -/
abbrev MvLaurent (s : ℕ) : Type := AddMonoidAlgebra ℤ (Fin s →₀ ℤ)

/-- Polynomials as Laurent polynomials. -/
noncomputable def toLaurent (s : ℕ) : MvPolynomial (Fin s) ℤ →+* MvLaurent s :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) : (Fin s →₀ ℕ) →+ (Fin s →₀ ℤ))

/-- The exponent vector `(1, …, 1)`. -/
noncomputable def onesZ (s : ℕ) : Fin s →₀ ℤ := Finsupp.equivFunOnFinite.symm fun _ => 1

/-- `(t_1⋯t_s)^k`, `k ∈ ℤ`. -/
noncomputable def tPow (s : ℕ) (k : ℤ) : MvLaurent s := AddMonoidAlgebra.single (k • onesZ s) 1

/-- Negative exponents of absolute value at most `W`: every exponent of the support is `≥ −W`. -/
def NegExpLe {s : ℕ} (W : ℕ) (q : MvLaurent s) : Prop :=
  ∀ e ∈ q.coeff.support, ∀ i, -(W : ℤ) ≤ e i

/-- `W`-bounded Laurent polynomials: exponents in `{−W, …, W}`, coefficients of absolute value
at most `2^W`. -/
def LBounded {s : ℕ} (W : ℕ) (q : MvLaurent s) : Prop :=
  (∀ e ∈ q.coeff.support, ∀ i, -(W : ℤ) ≤ e i ∧ e i ≤ W) ∧ ∀ e, |q.coeff e| ≤ 2 ^ W

/-- The shifted polynomial: the monomial `t^e` of `q` becomes `t^{e + (W, …, W)}` (exponents
truncated at `0`, which does not matter when `NegExpLe W q`). -/
noncomputable def shiftUp {s : ℕ} (W : ℕ) (q : MvLaurent s) : MvPolynomial (Fin s) ℤ :=
  q.coeff.sum fun e a =>
    MvPolynomial.monomial (Finsupp.mapRange Int.toNat Int.toNat_zero (e + (W : ℤ) • onesZ s)) a

/-- `rem:negative-costs` for Laurent constraint values: the shifted values are polynomials equal
to `(t_1⋯t_s)^W g`, and the partition function of the shifted instance is `(t_1⋯t_s)^{mW} Z(g)`. -/
def RemNegCostsLaurent : Prop :=
  ∀ (S : Shape) (s W : ℕ) (g : Fns S (MvLaurent s)), (∀ c y, NegExpLe W (g c y)) →
    (∀ c y, toLaurent s (shiftUp W (g c y)) = tPow s W * g c y) ∧
    toLaurent s (partitionFn S _ fun c y => shiftUp W (g c y)) =
      tPow s (S.m * W) * partitionFn S _ g

/-- `cor:genfun`(`it:genfun-poly`) with the shift, in the model of `RingCSPSpecGroup2.CorGenfun`: one
program per reduced shape of length `2^{c L/√log₂(2 + L/B)}`; for Laurent constraint values with
exponents in `{−W, …, W}` and coefficients of absolute value `≤ 2^W`, the partition function of
the shifted instance lies in the box of `CorGenfun` for `2W`, and if the program run over the
truncated ring (for `2W`) on the reduced shifted values outputs the image of `P` in that box, then
`Z(g) = (t_1⋯t_s)^{−mW} P`. -/
def RemNegCostsGenfun : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : Alg, ∀ S : Shape, S.Reduced →
    ComputesWithin A S
      ((2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)))) ∧
    ∀ s W : ℕ, 1 ≤ s → 1 ≤ W →
      ∀ g : Fns S (MvLaurent s), (∀ c y, LBounded W (g c y)) →
        (partitionFn S _ (fun c y => shiftUp W (g c y)) ∈
            Box s (S.m * (2 * W)) (2 ^ (genN S s (2 * W) - 1))) ∧
        ∀ P ∈ Box s (S.m * (2 * W)) (2 ^ (genN S s (2 * W) - 1)),
          (runSLP S (TruncRing s (genN S s (2 * W)) (S.m * (2 * W)))
              (fun c y => truncMap s (genN S s (2 * W)) (S.m * (2 * W)) (shiftUp W (g c y)))
              (A S)).getLast?
            = some (truncMap s (genN S s (2 * W)) (S.m * (2 * W)) P) →
          partitionFn S _ g = tPow s (-((S.m * W : ℕ) : ℤ)) * toLaurent s P

/-- `cor:genfun`(`it:genfun-poly`) with the shift and with bit costs, in the model of
`RingCSPSpecProg.CorGenfunBit` at `2W`: for every reduced shape and all `s, W ≥ 1`, a straight-line
program over `ℤ/2^N` (`N = genN S s (2W)`, `D = m(2W)`) whose oracle reads the coefficients of the
shifted values `shiftUp W (g c y)` reduced modulo `2^N`, run as an Algolean program at the bit
charges of `CorGenfunBit` (`(N+1)^2` per multiplication, `N + 1` per other query), with an output
map `out` from exponents to result indices such that the signed lifts of the output table are the
coefficients of a polynomial `Q` with `Z(g) = (t_1⋯t_s)^{−mW} Q`, at a cost of at most
`2^{c L/√log₂(2 + L/B)} (L + W + 2)^{c s}`. As in `CorGenfunBit`, register addressing and writing
the output are not charged; forming the shifted values is not charged either (deviation 2). -/
def RemNegCostsGenfunBit : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∃ (A : (S : Shape) → (s W : ℕ) →
        List (OInstr (RingCSPSpecProg.CoefIdx S s (S.m * (2 * W)))))
      (out : (S : Shape) → (s W : ℕ) → RingCSPSpecProg.Exps s (S.m * (2 * W)) → ℕ),
    ∀ S : Shape, S.Reduced → ∀ s W : ℕ, 1 ≤ s → 1 ≤ W →
      ∀ g : Fns S (MvLaurent s), (∀ c y, LBounded W (g c y)) →
        let N := genN S s (2 * W)
        let Mo := RingCSPSpecProg.oModel (RingCSPSpecProg.CoefIdx S s (S.m * (2 * W))) (ZMod (2 ^ N))
          (RingCSPSpecProg.coefOracle S s N (S.m * (2 * W)) fun c y => shiftUp W (g c y))
          ((N + 1) ^ 2) (N + 1)
        let P : Algolean.Algorithms.Prog
            (RingCSPSpecProg.OQ (RingCSPSpecProg.CoefIdx S s (S.m * (2 * W))) (ZMod (2 ^ N)))
            (List (ZMod (2 ^ N))) := RingCSPSpecProg.toProg (A S s W)
        partitionFn S _ g =
            tPow s (-((S.m * W : ℕ) : ℤ)) *
              toLaurent s (RingCSPSpecProg.decode fun e => (P.eval Mo).getD (out S s W e) 0) ∧
        ((P.time Mo : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) *
            (S.totalWidth + W + 2) ^ (c * s)

/-- Signed cost functions: `none` is the cost `∞`. -/
abbrev SCosts (S : Shape) : Type := (j : Fin S.m) → S.Assign (S.scope j) → Option ℤ

/-- The shift of `rem:negative-costs` on costs: `b ↦ b + W`. -/
def shiftCosts (S : Shape) (W : ℕ) (cost : SCosts S) : Costs S :=
  fun j y => (cost j y).map fun b : ℤ => (b + W).toNat

/-- `φ` is feasible: all its signed costs are finite. -/
def SFeasible (S : Shape) (cost : SCosts S) (φ : S.FullAssign) : Prop :=
  ∀ j, cost j (fun x => φ x) ≠ none

/-- The signed cost of `φ`. -/
def sTotCost (S : Shape) (cost : SCosts S) (φ : S.FullAssign) : ℤ :=
  ∑ j, (cost j (fun x => φ x)).getD 0

/-- The number of feasible assignments of signed cost `a`. -/
noncomputable def sCostCount (S : Shape) (cost : SCosts S) (a : ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter fun φ : S.FullAssign => SFeasible S cost φ ∧ sTotCost S cost φ = a).card

/-- The least signed cost of a feasible assignment (`⊤` if none). -/
noncomputable def sMinCost (S : Shape) (cost : SCosts S) : WithTop ℤ := by
  classical
  exact (Finset.univ.filter (SFeasible S cost)).inf fun φ => ((sTotCost S cost φ : ℤ) : WithTop ℤ)

/-- The largest signed cost of a feasible assignment (`⊥` if none). -/
noncomputable def sMaxCost (S : Shape) (cost : SCosts S) : WithBot ℤ := by
  classical
  exact (Finset.univ.filter (SFeasible S cost)).sup fun φ => ((sTotCost S cost φ : ℤ) : WithBot ℤ)

/-- Signed costs in `{−W, …, W} ∪ {∞}`. -/
def SCostsLe (S : Shape) (W : ℕ) (cost : SCosts S) : Prop :=
  ∀ j y b, cost j y = some b → -(W : ℤ) ≤ b ∧ b ≤ W

/-- `cor:genfun`(`it:genfun-costs`) for costs in `{−W, …, W} ∪ {∞}`, the counts, in the model of
`RingCSPSpecSpaceLogW.CorGenfunCostsLogW`: for every reduced shape, `W ≥ 1` and `a ∈ {−mW, …, mW}`, a
register program over `𝔾_{2,ν,β}` (`ν = costNu S`, `β = costBeta S (2W)`, every admissible `f`;
oracle: the shifted values) ending with the image of `u`, `u.val = N_a`; the bit costs summed over
all `a` are at most `2^{c L/√log₂(2 + L/B)} (L + W + 2)^c`, and every program has at most
`c (L+1)^c (log₂(W+2))^c` bits of registers. -/
def CorSignedCountsLogW : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : (S : Shape) → ℕ → ℤ → List (RInstr (CQG S)),
    ∀ S : Shape, S.Reduced → ∀ W : ℕ, 1 ≤ W →
      (∀ cost : SCosts S, SCostsLe S W cost →
        ∀ f : Polynomial ℤ, IsGaloisModulus 2 (costBeta S (2 * W)) f →
        ∀ a : ℤ, -((S.m * W : ℕ) : ℤ) ≤ a → a ≤ ((S.m * W : ℕ) : ℤ) →
        ∃ u : ZMod (2 ^ costNu S),
          algebraMap (ZMod (2 ^ costNu S)) (GalRing 2 (costNu S) f) u =
            rrun (costOracleG S (shiftCosts S W cost) (costNu S) (costBeta S (2 * W)) f)
              (A S W a) 0 ∧
          u.val = sCostCount S cost a) ∧
      (∑ a ∈ Finset.Icc (-((S.m * W : ℕ) : ℤ)) ((S.m * W : ℕ) : ℤ),
          ((gCost (costNu S) (costBeta S (2 * W)) (A S W a) : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) *
          (S.totalWidth + W + 2) ^ c ∧
      ∀ a : ℤ, -((S.m * W : ℕ) : ℤ) ≤ a → a ≤ ((S.m * W : ℕ) : ℤ) →
        ((gSpace (costNu S) (costBeta S (2 * W)) (A S W a) : ℕ) : ℝ) ≤
          c * (S.totalWidth + 1) ^ c * (Real.logb 2 ((W : ℝ) + 2)) ^ c

/-- `cor:genfun`(`it:genfun-costs`) for costs in `{−W, …, W} ∪ {∞}`, least and largest cost, in the
model of `RingCSPSpecSpaceLogW2.CorGenfunMinMaxLogW` (oracle: the shifted values): the least and the
largest label of a run with a nonzero result, minus `mW`, are the least and the largest signed
cost of a feasible assignment; same time and space bounds. -/
def CorSignedMinMaxLogW : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : (S : Shape) → ℕ → QAlg (CQG S),
    ∀ S : Shape, S.Reduced → ∀ W : ℕ, 1 ≤ W →
      (∀ cost : SCosts S, SCostsLe S W cost →
        ∀ f : Polynomial ℤ, IsGaloisModulus 2 (costBeta S (2 * W)) f →
          WithTop.map (fun a : ℕ => (a : ℤ) - ((S.m * W : ℕ) : ℤ))
              ((A S W).outMin
                (costOracleG S (shiftCosts S W cost) (costNu S) (costBeta S (2 * W)) f)) =
            sMinCost S cost ∧
          WithBot.map (fun a : ℕ => (a : ℤ) - ((S.m * W : ℕ) : ℤ))
              ((A S W).outMax
                (costOracleG S (shiftCosts S W cost) (costNu S) (costBeta S (2 * W)) f)) =
            sMaxCost S cost) ∧
      (((A S W).cost (costNu S) (costBeta S (2 * W)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) *
          (S.totalWidth + W + 2) ^ c ∧
      (((A S W).space (costNu S) (costBeta S (2 * W)) : ℕ) : ℝ) ≤
        c * (S.totalWidth + 1) ^ c * (Real.logb 2 ((W : ℝ) + 2)) ^ c

/-- `rem:negative-costs`, all parts. -/
def RemNegativeCosts : Prop :=
  RemNegCostsShift ∧ RemNegCostsLaurent ∧ RemNegCostsGenfun ∧ RemNegCostsGenfunBit ∧
    CorSignedCountsLogW ∧ CorSignedMinMaxLogW

/-! ## `rem:sum-squares` -/

/-- `(Σ X²)(Σ Y²)` over `K` is a sum of `k` squares of bilinear forms. -/
def SqRep (K : Type) [Field K] (N k : ℕ) : Prop :=
  ∃ G : Fin k → Fin N → Fin N → K, sqNorms K N = ∑ i, bilin (G i) ^ 2

/-- `(Σ X²)(Σ Y²)` over `K` is a sum of `k` products `f f'` of bilinear forms. -/
def ProdRep (K : Type) [Field K] (N k : ℕ) : Prop :=
  ∃ G G' : Fin k → Fin N → Fin N → K, sqNorms K N = ∑ i, bilin (G i) * bilin (G' i)

/-- `σ_K(N)`: the least number of squares. -/
noncomputable def sigmaF (K : Type) [Field K] (N : ℕ) : ℕ := sInf {k | SqRep K N k}

/-- `β_K(N)`: the least number of products. -/
noncomputable def betaF (K : Type) [Field K] (N : ℕ) : ℕ := sInf {k | ProdRep K N k}

/-- `ε(N)` for `N = 2^λ`: `((1+2√2) log₂(λ + 2) + log₂(2C))/λ`. -/
noncomputable def epsSos (C : ℝ) (lam : ℕ) : ℝ :=
  ((1 + 2 * Real.sqrt 2) * Real.logb 2 ((lam : ℝ) + 2) + Real.logb 2 (2 * C)) / lam

/-- `C` is a constant of `thm:sum-squares`(`it:sos-poly`): for every `λ ≥ 1` an integer identity
with `M ≤ C N^{√2} (log₂ N + 2)^{1+2√2}` products, `N = 2^λ`. -/
def SosPolyC (C : ℝ) : Prop :=
  ∀ lam : ℕ, 1 ≤ lam →
    ∃ (r : ℕ) (F F' : Fin r → Fin (2 ^ lam) → Fin (2 ^ lam) → ℤ),
      SosIdentity (2 ^ lam) r F F' ∧
      (r : ℝ) ≤ C * (2 : ℝ) ^ (Real.sqrt 2 * lam) * ((lam : ℝ) + 2) ^ (1 + 2 * Real.sqrt 2)

/-- A constant `C ≥ 1` as in the remark exists. -/
def RemSosConstant : Prop := ∃ C : ℝ, 1 ≤ C ∧ SosPolyC C

/-- `σ_ℂ(N) ≤ N^{√2 + ε(N)}` for every `N = 2^λ`, `λ ≥ 1`, given `C ≥ 1` as in the remark. -/
def RemSosComplexEps : Prop :=
  ∀ C : ℝ, 1 ≤ C → SosPolyC C → ∀ lam : ℕ, 1 ≤ lam →
    (sigmaF ℂ (2 ^ lam) : ℝ) ≤ ((2 ^ lam : ℕ) : ℝ) ^ (Real.sqrt 2 + epsSos C lam)

/-- `ε(N) = (1+2√2) log log N/log N + O(1/log N)`, with `log N = λ`. -/
def RemSosEpsAsymp : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, ∀ lam : ℕ, 1 ≤ lam →
    |epsSos C lam - (1 + 2 * Real.sqrt 2) * Real.logb 2 lam / lam| ≤ K / lam

/-- `β_F(N) ≤ M` over every field. -/
def RemSosBeta : Prop :=
  ∀ (N r : ℕ) (F F' : Fin r → Fin N → Fin N → ℤ), SosIdentity N r F F' →
    ∀ (K : Type) [Field K], betaF K N ≤ r

/-- `σ_F(N) ≤ p β_F(N)` over every field of odd characteristic `p`. -/
def RemSosSigmaOdd : Prop :=
  ∀ (K : Type) [Field K] (p : ℕ) [CharP K p], p.Prime → p ≠ 2 → ∀ N : ℕ,
    sigmaF K N ≤ p * betaF K N

/-- `σ_F(N) ≤ 2M` over every field of characteristic `≠ 2` containing `√−1`. -/
def RemSosSqrtNegOne : Prop :=
  ∀ (N r : ℕ) (F F' : Fin r → Fin N → Fin N → ℤ), SosIdentity N r F F' →
    ∀ (K : Type) [Field K], ringChar K ≠ 2 → (∃ i : K, i * i = -1) → sigmaF K N ≤ 2 * r

/-- In characteristic two, `(Σ X²)(Σ Y²) = ((Σ X)(Σ Y))²`, a single square. -/
def RemSosCharTwo : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] (N : ℕ),
    sqNorms K N = bilin (fun _ _ : Fin N => (1 : K)) ^ 2 ∧ sigmaF K N ≤ 1

/-- `rem:sum-squares`, packaged: a constant `C ≥ 1` of `it:sos-poly`, and for every `λ ≥ 1` an
identity with `M ≤ C N^{√2}(λ+2)^{1+2√2}` products for which all the bounds of the remark hold. -/
def RemSumSquaresPack : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ SosPolyC C ∧ ∀ lam : ℕ, 1 ≤ lam →
    ∃ M : ℕ, (∃ F F' : Fin M → Fin (2 ^ lam) → Fin (2 ^ lam) → ℤ, SosIdentity (2 ^ lam) M F F') ∧
      (M : ℝ) ≤ C * (2 : ℝ) ^ (Real.sqrt 2 * lam) * ((lam : ℝ) + 2) ^ (1 + 2 * Real.sqrt 2) ∧
      sigmaF ℂ (2 ^ lam) ≤ 2 * M ∧
      (sigmaF ℂ (2 ^ lam) : ℝ) ≤ ((2 ^ lam : ℕ) : ℝ) ^ (Real.sqrt 2 + epsSos C lam) ∧
      (∀ (K : Type) [Field K], betaF K (2 ^ lam) ≤ M) ∧
      (∀ (K : Type) [Field K] (p : ℕ) [CharP K p], p.Prime → p ≠ 2 →
        sigmaF K (2 ^ lam) ≤ p * betaF K (2 ^ lam) ∧ p * betaF K (2 ^ lam) ≤ p * M) ∧
      (∀ (K : Type) [Field K], ringChar K ≠ 2 → (∃ i : K, i * i = -1) →
        sigmaF K (2 ^ lam) ≤ 2 * M)

/-- The infima defining `σ_F` and `β_F` are attained: a representation of that size exists. -/
def SosAttained : Prop :=
  ∀ (K : Type) [Field K] (N : ℕ), SqRep K N (sigmaF K N) ∧ ProdRep K N (betaF K N)

/-- `rem:sum-squares`, all parts. -/
def RemSumSquares : Prop :=
  RemSosConstant ∧ RemSosComplexEps ∧ RemSosEpsAsymp ∧ RemSosBeta ∧ RemSosSigmaOdd ∧
    RemSosSqrtNegOne ∧ RemSosCharTwo ∧ SosAttained ∧ RemSumSquaresPack

/-! ## `rem:bond-two` -/

/-- Bond sizes of a chain of `r` factors with bond dimension `χ`: the outer bonds `0` and `r`
have size `1`, the others `χ` (as `RingCSPSpecGroup2.MPSShape.bond`). -/
def bnd (r χ j : ℕ) : ℕ := if j = 0 ∨ j = r then 1 else χ

/-- Factors `H_{i+1}(ℓ_i, y_{i+1}, ℓ_{i+1})` of a chain of `r` factors, domains `d i`. -/
abbrev MPSFac (R : Type) (r χ : ℕ) (d : Fin r → ℕ) : Type :=
  (i : Fin r) → Fin (bnd r χ i) → Fin (d i) → Fin (bnd r χ (i + 1)) → R

/-- `Σ_ℓ Π_i H_{i+1}(ℓ_i, y_{i+1}, ℓ_{i+1})` (as `RingCSPSpecGroup2.MPSShape.constraintFn`). -/
def mpsEval {R : Type} [CommRing R] {r χ : ℕ} {d : Fin r → ℕ} (H : MPSFac R r χ d)
    (y : (i : Fin r) → Fin (d i)) : R :=
  ∑ ℓ : (j : Fin (r + 1)) → Fin (bnd r χ j),
    ∏ i : Fin r, H i (ℓ ⟨i, by omega⟩) (y i) (ℓ ⟨i + 1, by omega⟩)

/-- `f` on `r` ordered Boolean variables is in matrix-product form of bond dimension `χ`. -/
def HasBondDim (R : Type) [CommRing R] (r χ : ℕ) (f : (Fin r → Fin 2) → R) : Prop :=
  ∃ H : MPSFac R r χ (fun _ => 2), ∀ y, f y = mpsEval H y

/-- Factors of this form for the constraints of an `MPSShape` are its factor oracle: the notion
of `HasBondDim` is that of `RingCSPSpecGroup2.CorStructured`. -/
def MPSRealise : Prop :=
  ∀ (M : MPSShape) (R : Type) [CommRing R]
    (H : (c : Fin M.S.m) → MPSFac R (M.arity c) M.p (fun i => M.S.dom ((M.ord c).get i))),
    ∃ h : M.Query → R, ∀ c φ,
      M.constraintFn h c φ = mpsEval (H c) (fun i => φ ((M.ord c).get i))

/-- Bond dimension is monotone in `χ`: a form of bond dimension `χ` is one of bond dimension `χ'`
for every `χ' ≥ χ`. This makes "bond dimension at most `χ'`" literal. -/
def HasBondDimMono : Prop :=
  ∀ (R : Type) [CommRing R] (r χ χ' : ℕ), χ ≤ χ' →
    ∀ f : (Fin r → Fin 2) → R, HasBondDim R r χ f → HasBondDim R r χ' f

/-- The number of ones. -/
def numOnes {r : ℕ} (y : Fin r → Fin 2) : ℕ := ∑ i, (y i : ℕ)

/-- Parity constraint `[Σ y_i ≡ b (mod 2)]`. -/
def parityFn (R : Type) [CommRing R] {r : ℕ} (b : ℕ) (y : Fin r → Fin 2) : R :=
  if numOnes y % 2 = b % 2 then 1 else 0

/-- The clause with signs `s` (literal `i` satisfied iff `y_i = s_i`). -/
def clauseFn (R : Type) [CommRing R] {r : ℕ} (s : Fin r → Fin 2) (y : Fin r → Fin 2) : R :=
  if ∃ i, y i = s i then 1 else 0

/-- "Exactly one". -/
def exactlyOneFn (R : Type) [CommRing R] {r : ℕ} (y : Fin r → Fin 2) : R :=
  if numOnes y = 1 then 1 else 0

/-- "At most one". -/
def atMostOneFn (R : Type) [CommRing R] {r : ℕ} (y : Fin r → Fin 2) : R :=
  if numOnes y ≤ 1 then 1 else 0

/-- `t^a` on the satisfying assignments of the clause with signs `s`, `1` on the others. -/
def clausePowFn {R : Type} [CommRing R] {r : ℕ} (t : R) (a : ℕ) (s : Fin r → Fin 2)
    (y : Fin r → Fin 2) : R :=
  if ∃ i, y i = s i then t ^ a else 1

/-- A function of `min(h, number of ones)`. -/
def minCountFn {R : Type} [CommRing R] {r : ℕ} (h : ℕ) (g : ℕ → R) (y : Fin r → Fin 2) : R :=
  g (min h (numOnes y))

/-- `rem:bond-two`, over every commutative ring and for every `r ≥ 1`. -/
def RemBondTwo : Prop :=
  ∀ (R : Type) [CommRing R] (r : ℕ), 1 ≤ r →
    (∀ b : ℕ, HasBondDim R r 2 (parityFn R b)) ∧
    (∀ s : Fin r → Fin 2, HasBondDim R r 2 (clauseFn R s)) ∧
    HasBondDim R r 2 (exactlyOneFn R) ∧
    HasBondDim R r 2 (atMostOneFn R) ∧
    (∀ (t : R) (a : ℕ) (s : Fin r → Fin 2), HasBondDim R r 2 (clausePowFn t a s)) ∧
    ∀ h : ℕ, 1 ≤ h → ∀ g : ℕ → R, HasBondDim R r (h + 1) (minCountFn h g)

/-- All statements of this file. -/
def LastB : Prop :=
  RemNegativeCosts ∧ RemSumSquares ∧ (MPSRealise ∧ HasBondDimMono ∧ RemBondTwo)

end RingCSPSpecLastB
