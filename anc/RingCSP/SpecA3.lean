/-
Ring CSP paper, Lean specification A3 (statements only, no proofs).

Statements.

* `rem:necessary` (both versions of the paper).
  (i) `RemNecessaryUpper`: one algorithm and one absolute `c ≥ 1` such that the algorithm has the
  bound of `thm:rcsp-sqrt` with constant `c` and, for every `ε ∈ (0, 1]`, the bound
  `C_ε^B · 2^{εL}` of `thm:rcsp` with `log₂ C_ε = c · 2^{(c/ε)²}` (`cEps`).
  (ii) `RemNecessaryLower`: over every nontrivial commutative ring, a straight-line program (the
  model of `RingCSPSpec`, Part A) that outputs the partition function of the instance with one
  variable of `d` values (width `B = log₂ d`) and one constraint with scope `{x}`, for every
  constraint function `f`, contains the instruction `eval 0 y` for each of the `d` points `y`;
  so it has at least `d = 2^B` distinct evaluation instructions and length at least `d`.
  `RemNecessaryLowerC`: hence any `(C, A)` satisfying the bound of `RingCSPSpec.ThmRcsp` for some `ε`
  on all reduced shapes has `C ≥ 2^{1-ε}` (from the instance with `d = 2`, `B = L = 1`).
  `RemNecessaryLowerW`: the same with `d = 2^B` and in terms of `maxWidth` (`= B`), as in the paper.
  `RemNecessaryLowerProg`: the lower bound for every deterministic algorithm in Algolean's
  free-monad query model (`OQ`, `oModel` of `RingCSPSpecProg.lean`), which may branch on ring values
  and compute anything between queries for free: a program that returns `Z = Σ_x f(x)` for every
  `f` makes at least `d` oracle queries on the run with `f = 0` (`qCountModel` charges 1 per oracle
  query and 0 per ring operation). This is the paper's statement; for a lower bound the free
  monad is the more general model (a straight-line program is a special case).

* `rem:cost` (the paper), in the query model of `RingCSPSpecProg.lean`.
  `RemCostTime`: if every query costs at most `t` (`cm, co ≤ t`), the time of `toProg P` is at
  most `t · |P|`. `RemCostCall`: if a program `P` queries an oracle `Q` and each answer `q` is
  itself computed by a straight-line program `G q` over an oracle `Q'` (the caller computes the
  constraint functions of the callee) of time at most `t`, then one straight-line program `P'`
  over `Q'`, of time at most `t · |P|`, computes all results of `P` (at the positions `idx k`) and
  ends with the last result of `P`, over every ring and every oracle. The time of `G q` is
  measured in the same model (`oModel` with the same costs): the caller computes each constraint
  value of the callee by a straight-line program over the same ring. The paper's `O(t_op r)` is stated
  with constant 1. The reduction from operations to bit costs over `ℤ/2^N` is the cost model
  `(N+1)^2` per multiplication, `N+1` per other query, as in `RingCSPSpecProg.CorGenfunBit`.

* `lem:recovery` (the paper), for `T^s_{N,D} = RingCSPSpecGroup2.TruncRing s N D`
  (reused, with `truncMap`). `truncCoeff x e` is the coefficient of `t^e` of a representative
  (`e` with every exponent `≤ D`).
  `LemRecoveryHom`: the run of any straight-line program over `T^s_{N,D}` on the reduced constraint
  values is the image of its run over `ℤ[t]`; in particular the partition function maps to the
  partition function. (An "expression built by additions and multiplications from elements of
  `ℤ[t]`" is a straight-line program whose evaluation instructions read these elements.)
  `LemRecoveryCoeff`: `truncCoeff` does not depend on the representative, an element is determined
  by its table of coefficients, and the coefficients of the image of `P` are those of `P` modulo
  `2^N`. `LemRecoveryLift`: recovery by the signed lift (`valMinAbs`) if the coefficient lies in
  `(-2^{N-1}, 2^{N-1})`, and by `val` if it lies in `[0, 2^N)`.
  `LemRecoveryCost`: for each ring operation (`0, 1, −x, x + y, x · y`) one straight-line program
  over `ℤ/2^N`, reading the coefficient tables of the operands `x, y` through oracle queries,
  outputs the table of the result, at bit cost (as in `CorGenfunBit`) at most
  `10 · (N+1)² · (D+1)^{2s}` (the paper: `poly(N) · (D+1)^{O(s)}`).
  `LemRecoveryRun`: the composition of `Hom` and `Lift`: the output of a straight-line program run
  over `T^s_{N,D}` on the reduced values determines the coefficients (of exponents `≤ D`) of its
  value over `ℤ[t]`, when these lie in `(-2^{N-1}, 2^{N-1})`.

* `lem:grouping-balanced` (the paper). `LemGroupingBalancedW`: the weight form, in the
  style of `RingCSP.Rcsp.grouping` and `grouping_chernoff` (constraints `ι`, `g = |ι|`, symmetric
  nonnegative weights `w a b` with zero diagonal, row sums `≤ P`, entries `≤ P/g`): a map
  `π : ι → Fin K` with all classes of size `g/K` and, for all classes `A, A'` (equal or not),
  `Σ_{π a = A, π b = A'} w a b ≤ (Σ_{a,b} w a b + 2ζgP)/K²` (the display in the paper's proof;
  `Σ_{a,b} w a b = 2w(X)` for a read-twice instance).
  `LemGroupingBalanced`: the statement for read-twice shapes (`RingCSPSpecGroup2.ReadTwice`), with the
  width shared by two classes (`classShared`) and the width of the variables internal to a class
  (`classInternal`, the variables shared by two constraints of the class). Hypotheses as in the
  paper: `K ∣ g`, `ζ ∈ (0,1]`, `P > 0`, `2ζ²g ≥ K ln(2gK)`, constraint widths `≤ P`, pairwise
  shared widths `≤ P/g`. Deviation: the paper has `g ≥ 2`, and so do we; `K ≥ 1` as in the paper.
  `RingCSPSpecGroup2.ReadTwice` must stay "exactly two scopes": `classInternal` counts the variables
  all of whose scopes lie in the class, which is the paper's internal width only for degree 2.

* `rem:pieces-count` (the paper), as a theorem on sums of squares
  (`RemPiecesCount = ThmSumSquares ∧ SosAllRings ∧ SosComplex`). With `N = 2^λ`:
  (a) `SosIdentity`, `SosAllRings`: `(Σ_x X_x²)(Σ_y Y_y²) = Σ_{i<r} f_i f'_i` in `ℤ[X, Y]`, with
  `f_i, f'_i` bilinear forms with integer coefficients and no scalar factor; hence over every
  commutative ring, every field included.
  (b) `ThmSumSquares`: `r ≤ sosBound λ = (4h+1)(2h+1)·e^{2π√(h/3)}`, with `h = h(λ)` the least
  `h ≥ 2` with `p(h) ≥ 2^λ` (fully explicit; it uses only `p(n) ≤ e^{π√(2n/3)}`), and
  `r ≤ 2^{√2 λ + D φ(λ)}`, `φ(λ) = √λ log₂(λ+2)`, for an absolute `D` (this is `N^{√2+o(1)}`).
  (c) `SosComplex`: over `ℂ`, a sum of at most `2r` squares of bilinear forms (`σ_ℂ(N) ≤ 2r`).
  Deviation: the paper's count `O(N^{√2}(log N)^{4+2√2})` needs `c_HR√h ≤ λ + log h + O(1)`, a
  lower bound on `p(n)` with a logarithmic error; the Lean development has only the lower bound
  `log p(n) ≥ π√(2n/3) − D_L n^{1/4}√log(n+2) − D_L` (`RingCSP.Rcsp.hr_lower`, `D_L` not explicit),
  which gives the factor `2^{Dφ(λ)}`. The explicit closed form in `h(λ)` is the paper's
  intermediate bound `(4h+1)(2h+1)·2^{√2 c_HR √h + C_HR}` with `C_HR = 0`.
  `SosBoundRate`: `sosBound λ ≤ 2^{√2λ + Dφ(λ)}` (from `hr_lower` at `h − 1`, the minimality of
  `h` and `h = O(λ²)`), so the rate of the explicit function is certified; the bound
  `r ≤ 2^{√2λ+Dφ(λ)}` of `ThmSumSquares` is a corollary.
  Packaged statement (`ThmSumSquaresPack`), quotable as one theorem: there is `D` such that for
  every `λ ≥ 1` there are `r` and integer matrices `F_i, F'_i` (`i < r`) with
  `r ≤ (4h+1)(2h+1)e^{2π√(h/3)} ≤ 2^{√2λ + Dφ(λ)}`, the identity
  `(Σ X_x²)(Σ Y_y²) = Σ_i f_i f'_i` over every commutative ring, and complex matrices `G_j`
  (`j < 2r`) with `(Σ X_x²)(Σ Y_y²) = Σ_j g_j²` over `ℂ` (so `σ_ℂ(N) ≤ 2r ≤ 2·2^{√2λ+Dφ(λ)}`).
  Numerically (exact `p(h)`, computed for `λ ≤ 420`), `sosBound λ < N² = 4^λ` from `λ = 63` on, and
  `sosBound λ < N^{1.62}` (Hrubeš) from `λ = 236` on.

* `cor:large-constraints`, operations part only (`CorLargeConstraints`): one algorithm (straight-
  line programs of `RingCSPSpec`) and an absolute `C` such that, for all reals `a ≥ 1`, `c ∈ (0,1]` and
  every integer `n ≥ 2` (the paper's number of variables, before the reduction), on reduced shapes
  with at most `n` variables, all Boolean (`dom x = 2`), `Σ_j |S_j| ≤ an` and `|S_j| ≤ n^{1-c}`,
  the program has at most `2^{C a n/√(c log₂ n)}` instructions and computes the partition
  function. Deviation: the shape itself is `Shape.Reduced`, as in all Part A statements; `n` is a
  free parameter bounding its number of variables, so the instance before the reduction may have
  had up to `n` variables. The reduction step itself (removing constraints with empty scope and
  variables in no scope) is not stated: the number of constraints with empty scope is not bounded
  by the hypotheses, so it cannot be absorbed into the bound. The "polynomial space" part is not stated here: it
  will be stated on the space model of `RingCSPSpecSpace.lean`.
-/
module

public import RingCSP.SpecProg

@[expose] public section

namespace RingCSPSpecA3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg Algolean.Algorithms

/-! ## `rem:necessary` -/

/-- `C_ε = 2^{c · 2^{(c/ε)²}}`. -/
noncomputable def cEps (c ε : ℝ) : ℝ := (2 : ℝ) ^ (c * (2 : ℝ) ^ ((c / ε) ^ 2))

/-- Paper `rem:necessary`, upper bound: the algorithm of `thm:rcsp-sqrt` (with its constant
`c ≥ 1`) satisfies the bound of `thm:rcsp` with `log₂ C_ε = c · 2^{(c/ε)²}` for every
`ε ∈ (0, 1]`. -/
def RemNecessaryUpper : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∃ A : Alg, ∀ S : Shape, S.Reduced →
    ComputesWithin A S
      ((2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)))) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ComputesWithin A S (cEps c ε ^ S.maxWidth * (2 : ℝ) ^ (ε * S.totalWidth))

/-- One variable with `d` values and one constraint whose scope is that variable. -/
def oneVarShape (d : ℕ) (hd : 0 < d) : Shape where
  n := 1
  m := 1
  dom := fun _ => d
  dom_pos := fun _ => hd
  scope := fun _ => Finset.univ

/-- The constraint of `oneVarShape`. -/
def oneC (d : ℕ) (hd : 0 < d) : Fin (oneVarShape d hd).m := ⟨0, Nat.one_pos⟩

/-- Paper `rem:necessary`, lower bound, in the straight-line-program model: over a nontrivial
commutative ring, a program that outputs `Z = Σ_x f(x)` for every `f` evaluates `f` at every one
of the `d` points, so it has at least `d` distinct evaluation instructions. -/
def RemNecessaryLower : Prop :=
  ∀ (R : Type) [CommRing R] [Nontrivial R] (d : ℕ) (hd : 0 < d)
    (P : List (Instr (oneVarShape d hd))),
    (∀ f : Fns (oneVarShape d hd) R,
      (runSLP (oneVarShape d hd) R f P).getLast? = some (partitionFn (oneVarShape d hd) R f)) →
    (∀ y : (oneVarShape d hd).Assign ((oneVarShape d hd).scope (oneC d hd)),
      Instr.eval (oneC d hd) y ∈ P) ∧
      d ≤ P.length

/-- Paper `rem:necessary`, consequence of the lower bound: the constant of `thm:rcsp` satisfies
`C_ε ≥ 2^{1-ε}`. -/
def RemNecessaryLowerC : Prop :=
  ∀ (ε C : ℝ) (A : Alg),
    (∀ S : Shape, S.Reduced →
      ComputesWithin A S (C ^ S.maxWidth * (2 : ℝ) ^ (ε * S.totalWidth))) →
    (2 : ℝ) ^ (1 - ε) ≤ C

/-- Paper `rem:necessary`, lower bound with `d = 2^B`, phrased with `maxWidth` (`= B`): a
straight-line program for the partition function of the instance with one variable of width `B`
and one unary constraint has at least `2^{maxWidth}` instructions. -/
def RemNecessaryLowerW : Prop :=
  ∀ (R : Type) [CommRing R] [Nontrivial R] (B : ℕ) (P : List (Instr (oneVarShape (2 ^ B)
      (Nat.two_pow_pos B)))),
    (∀ f : Fns (oneVarShape (2 ^ B) (Nat.two_pow_pos B)) R,
      (runSLP _ R f P).getLast? = some (partitionFn (oneVarShape (2 ^ B) (Nat.two_pow_pos B)) R f)) →
    (oneVarShape (2 ^ B) (Nat.two_pow_pos B)).maxWidth = B ∧
      (2 : ℝ) ^ (oneVarShape (2 ^ B) (Nat.two_pow_pos B)).maxWidth ≤ P.length

/-- The query-counting model: the operations of `oModel`, with cost 1 per oracle query and 0 per
ring operation. -/
def qCountModel (Q R : Type) [CommRing R] (h : Q → R) : Model (OQ Q R) ℕ where
  evalQuery
    | .zero => 0
    | .one => 1
    | .neg a => -a
    | .add a b => a + b
    | .mul a b => a * b
    | .query q => h q
  cost
    | .query _ => 1
    | _ => 0

/-- Paper `rem:necessary`, lower bound for every deterministic algorithm in the free-monad query
model: a program that returns `Z = Σ_x f(x)` for every `f` makes at least `d` oracle queries on the
run with `f = 0`. -/
def RemNecessaryLowerProg : Prop :=
  ∀ (R : Type) [CommRing R] [Nontrivial R] (d : ℕ) (hd : 0 < d)
    (P : Prog (OQ (EvalIdx (oneVarShape d hd)) R) R),
    (∀ f : Fns (oneVarShape d hd) R,
      P.eval (oModel _ R (fun q => f q.1 q.2) 1 1) = partitionFn (oneVarShape d hd) R f) →
    d ≤ P.time (qCountModel _ R (fun _ => 0))

/-! ## `rem:cost` -/

/-- Paper `rem:cost`, first sentence, in the query model: with every query cost at most `t`,
the time of the program is at most `t · |P|`. -/
def RemCostTime : Prop :=
  ∀ (Q R : Type) [CommRing R] (h : Q → R) (cm co t : ℕ), cm ≤ t → co ≤ t →
    ∀ P : List (OInstr Q),
      (toProg P : Prog (OQ Q R) (List R)).time (oModel Q R h cm co) ≤ t * P.length

/-- The value computed by a straight-line program: its last result (0 for the empty program). -/
def lastVal {Q R : Type} [CommRing R] (h : Q → R) (G : List (OInstr Q)) : R :=
  (runO R h G).getLastD 0

/-- Paper `rem:cost`, second sentence: a caller that computes each oracle answer `q` of the
callee `P` by a program `G q` of time at most `t` (in the same cost model) gives one program of
time at most `t · |P|` that computes the results of `P`. -/
def RemCostCall : Prop :=
  ∀ (Q Q' : Type) (P : List (OInstr Q)) (G : Q → List (OInstr Q')) (cm co t : ℕ),
    cm ≤ t → co ≤ t → (∀ q, G q ≠ []) →
    (∀ (q : Q) (R : Type) [CommRing R] (h : Q' → R),
      (toProg (G q) : Prog (OQ Q' R) (List R)).time (oModel Q' R h cm co) ≤ t) →
    ∃ (P' : List (OInstr Q')) (idx : ℕ → ℕ), ∀ (R : Type) [CommRing R] (h : Q' → R),
      (∀ k < P.length,
        (runO R h P').getD (idx k) 0 = (runO R (fun q => lastVal h (G q)) P).getD k 0) ∧
      (runO R h P').getLast? = (runO R (fun q => lastVal h (G q)) P).getLast? ∧
      (toProg P' : Prog (OQ Q' R) (List R)).time (oModel Q' R h cm co) ≤ t * P.length

/-! ## `lem:recovery` -/

/-- The coefficient of `t^e` of an element of the truncated ring (read off a representative; it
does not depend on the representative, `LemRecoveryCoeff`). -/
noncomputable def truncCoeff {s N D : ℕ} (x : TruncRing s N D) (e : Exps s D) : ZMod (2 ^ N) :=
  (Classical.choose (Ideal.Quotient.mk_surjective x)).coeff (expOf e)

/-- Paper `lem:recovery`, reduction: the run of any straight-line program over `T^s_{N,D}` on
the reduced constraint values is the image of its run over `ℤ[t_1,…,t_s]`; so is the partition
function. -/
def LemRecoveryHom : Prop :=
  ∀ (S : Shape) (s N D : ℕ) (f : Fns S (MvPolynomial (Fin s) ℤ)) (P : List (Instr S)),
    runSLP S (TruncRing s N D) (fun c y => truncMap s N D (f c y)) P =
      (runSLP S _ f P).map (truncMap s N D) ∧
    partitionFn S (TruncRing s N D) (fun c y => truncMap s N D (f c y)) =
      truncMap s N D (partitionFn S _ f)

/-- Paper `lem:recovery`, coefficients: `truncCoeff` is the coefficient of any representative,
an element is determined by its coefficients, and the coefficients of the image of `P` are those
of `P` modulo `2^N`. -/
def LemRecoveryCoeff : Prop :=
  ∀ s N D : ℕ,
    (∀ (Q : MvPolynomial (Fin s) (ZMod (2 ^ N))) (e : Exps s D),
      truncCoeff (Ideal.Quotient.mk _ Q : TruncRing s N D) e = Q.coeff (expOf e)) ∧
    (∀ x y : TruncRing s N D, (∀ e, truncCoeff x e = truncCoeff y e) → x = y) ∧
    ∀ (P : MvPolynomial (Fin s) ℤ) (e : Exps s D),
      truncCoeff (truncMap s N D P) e = ((P.coeff (expOf e) : ℤ) : ZMod (2 ^ N))

/-- Paper `lem:recovery`, recovery of a coefficient from its residue: by the signed lift if it
lies in `(-2^{N-1}, 2^{N-1})`, by `val` if it lies in `[0, 2^N)`. -/
def LemRecoveryLift : Prop :=
  ∀ s N D : ℕ, 1 ≤ N → ∀ (P : MvPolynomial (Fin s) ℤ) (e : Exps s D),
    (|P.coeff (expOf e)| < 2 ^ (N - 1) →
      (truncCoeff (truncMap s N D P) e).valMinAbs = P.coeff (expOf e)) ∧
    (0 ≤ P.coeff (expOf e) → P.coeff (expOf e) < 2 ^ N →
      ((truncCoeff (truncMap s N D P) e).val : ℤ) = P.coeff (expOf e))

/-- A ring operation with at most two operands. -/
inductive ROp where
  | zero
  | one
  | neg
  | add
  | mul

/-- The value of a ring operation on the operands `x, y` (`y` is ignored by `neg`, both by the
constants). -/
def ROp.eval {T : Type} [CommRing T] : ROp → T → T → T
  | .zero, _, _ => 0
  | .one, _, _ => 1
  | .neg, x, _ => -x
  | .add, x, y => x + y
  | .mul, x, y => x * y

/-- Oracle indices for a ring operation on `T^s_{N,D}`: an operand (0 or 1) and an exponent. -/
abbrev OpIdx (s D : ℕ) : Type := Fin 2 × Exps s D

/-- The oracle of the operands `x` (index 0) and `y` (index 1): their coefficients. -/
noncomputable def opOracle {s N D : ℕ} (x y : TruncRing s N D) : OpIdx s D → ZMod (2 ^ N) :=
  fun q => truncCoeff (if q.1 = 0 then x else y) q.2

/-- Paper `lem:recovery`, bit cost of a ring operation: for each operation one straight-line
program over `ℤ/2^N`, reading the coefficients of the operands, outputs the coefficients of the
result (at the indices `out e`), at bit cost at most `10 (N+1)² (D+1)^{2s}`. -/
def LemRecoveryCost : Prop :=
  ∀ (s N D : ℕ) (op : ROp), ∃ (P : List (OInstr (OpIdx s D))) (out : Exps s D → ℕ),
    ∀ x y : TruncRing s N D,
      (∀ e, ((toProg P : Prog (OQ (OpIdx s D) (ZMod (2 ^ N))) (List (ZMod (2 ^ N)))).eval
          (oModel _ _ (opOracle x y) ((N + 1) ^ 2) (N + 1))).getD (out e) 0 =
        truncCoeff (op.eval x y) e) ∧
      (toProg P : Prog (OQ (OpIdx s D) (ZMod (2 ^ N))) (List (ZMod (2 ^ N)))).time
          (oModel _ _ (opOracle x y) ((N + 1) ^ 2) (N + 1)) ≤
        10 * (N + 1) ^ 2 * (D + 1) ^ (2 * s)

/-- Paper `lem:recovery`, `Hom` and `Lift` composed: the output of a program over `T^s_{N,D}`, run
on the reduced constraint values, determines the coefficients of exponents `≤ D` of its value over
`ℤ[t]` that lie in `(-2^{N-1}, 2^{N-1})`. -/
def LemRecoveryRun : Prop :=
  ∀ (S : Shape) (s N D : ℕ) (f : Fns S (MvPolynomial (Fin s) ℤ)) (P : List (Instr S))
    (V : MvPolynomial (Fin s) ℤ), 1 ≤ N →
    (runSLP S _ f P).getLast? = some V →
    ∀ e : Exps s D, |V.coeff (expOf e)| < 2 ^ (N - 1) →
      ∃ x : TruncRing s N D,
        (runSLP S (TruncRing s N D) (fun c y => truncMap s N D (f c y)) P).getLast? = some x ∧
        (truncCoeff x e).valMinAbs = V.coeff (expOf e)

/-- Paper `lem:recovery`, all parts. -/
def LemRecovery : Prop :=
  LemRecoveryHom ∧ LemRecoveryCoeff ∧ LemRecoveryLift ∧ LemRecoveryCost

/-! ## `lem:grouping-balanced` -/

/-- Paper `lem:grouping-balanced`, weight form (as `RingCSP.Rcsp.grouping`): constraints `ι`,
`g = |ι|`, `w a b` the width shared by `a` and `b`. -/
def LemGroupingBalancedW : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℕ) (w : ι → ι → ℝ) (ζ P : ℝ),
    2 ≤ Fintype.card ι → 1 ≤ K → K ∣ Fintype.card ι → 0 < ζ → ζ ≤ 1 → 0 < P →
    (K : ℝ) * Real.log (2 * Fintype.card ι * K) ≤ 2 * ζ ^ 2 * Fintype.card ι →
    (∀ a b, w a b = w b a) → (∀ a b, 0 ≤ w a b) → (∀ a, w a a = 0) →
    (∀ a, ∑ b, w a b ≤ P) → (∀ a b, w a b ≤ P / Fintype.card ι) →
    ∃ π : ι → Fin K,
      (∀ A, (Finset.univ.filter fun a => π a = A).card = Fintype.card ι / K) ∧
      ∀ A A', ∑ a, ∑ b, (if π a = A ∧ π b = A' then w a b else 0) ≤
        ((∑ a, ∑ b, w a b) + 2 * ζ * Fintype.card ι * P) / (K : ℝ) ^ 2

open Classical in
/-- The width of the variables shared by the constraints `a` and `b`. -/
noncomputable def pairWidth (S : Shape) (a b : Fin S.m) : ℝ :=
  ∑ x ∈ S.scope a ∩ S.scope b, S.width x

open Classical in
/-- The width of the variables that lie in a scope of class `A` and in a scope of class `A'`
(for `A ≠ A'` and a read-twice shape: the variables shared by the classes in `I/π`). -/
noncomputable def classShared (S : Shape) {K : ℕ} (π : Fin S.m → Fin K) (A A' : Fin K) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin S.n =>
      (∃ a, π a = A ∧ x ∈ S.scope a) ∧ ∃ b, π b = A' ∧ x ∈ S.scope b), S.width x

open Classical in
/-- The internal width of class `A`: the variables that lie in some scope, all of whose scopes
belong to class `A` (for a read-twice shape: the variables shared by two constraints of `A`). -/
noncomputable def classInternal (S : Shape) {K : ℕ} (π : Fin S.m → Fin K) (A : Fin K) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin S.n =>
      (∃ a, x ∈ S.scope a) ∧ ∀ a, x ∈ S.scope a → π a = A), S.width x

/-- Paper `lem:grouping-balanced`, for read-twice shapes. -/
def LemGroupingBalanced : Prop :=
  ∀ (S : Shape) (K : ℕ) (ζ P : ℝ), ReadTwice S → 2 ≤ S.m → 1 ≤ K → K ∣ S.m →
    0 < ζ → ζ ≤ 1 → 0 < P →
    (K : ℝ) * Real.log (2 * S.m * K) ≤ 2 * ζ ^ 2 * S.m →
    (∀ a, S.cwidth a ≤ P) → (∀ a b, a ≠ b → pairWidth S a b ≤ P / S.m) →
    ∃ π : Fin S.m → Fin K,
      (∀ A, (Finset.univ.filter fun a => π a = A).card = S.m / K) ∧
      (∀ A A', A ≠ A' → classShared S π A A' ≤ (2 * varWidth S + 2 * ζ * S.m * P) / (K : ℝ) ^ 2) ∧
      ∀ A, classInternal S π A ≤ (varWidth S + ζ * S.m * P) / (K : ℝ) ^ 2

/-! ## `rem:pieces-count`: sums of squares -/

/-- `φ(λ) = √λ · log₂(λ + 2)` (the lower-order term of the Lean form of `lem:pieces`). -/
noncomputable def phiA3 (lam : ℝ) : ℝ := Real.sqrt lam * Real.logb 2 (lam + 2)

/-- The bilinear form `Σ_{x,y} M x y · X_x Y_y`, with `X_x = X (inl x)` and `Y_y = X (inr y)`. -/
noncomputable def bilin {R : Type} [CommRing R] {N : ℕ} (M : Fin N → Fin N → R) :
    MvPolynomial (Fin N ⊕ Fin N) R :=
  ∑ x, ∑ y, MvPolynomial.C (M x y) * MvPolynomial.X (Sum.inl x) * MvPolynomial.X (Sum.inr y)

/-- `(Σ_x X_x²)(Σ_y Y_y²)`. -/
noncomputable def sqNorms (R : Type) [CommRing R] (N : ℕ) : MvPolynomial (Fin N ⊕ Fin N) R :=
  (∑ x : Fin N, MvPolynomial.X (Sum.inl x) ^ 2) * ∑ y : Fin N, MvPolynomial.X (Sum.inr y) ^ 2

/-- `h(λ)`: the least `h ≥ 2` with `p(h) ≥ 2^λ` (`p` the partition function), as in the
construction of `lem:pieces`. -/
noncomputable def hLam (lam : ℕ) : ℕ := by
  classical
  exact if h : ∃ h, 2 ≤ h ∧ 2 ^ lam ≤ Fintype.card (Nat.Partition h) then Nat.find h else 2

/-- The explicit bound `(4h+1)(2h+1) · e^{2π√(h/3)}`, `h = h(λ)`: `4h+1` pieces, each split
across the cut with fewer labels, `√(R^row R^col) ≤ (2h+1)√(p(a)p(b))` with `a + b = 4h`, and
`p(n) ≤ e^{π√(2n/3)}`. -/
noncomputable def sosBound (lam : ℕ) : ℝ :=
  (4 * hLam lam + 1) * (2 * hLam lam + 1) * Real.exp (2 * Real.pi * Real.sqrt (hLam lam / 3))

/-- `(Σ_x X_x²)(Σ_y Y_y²)` over `ℤ` is the sum of the `r` products `f_i f'_i` of the bilinear
forms with integer matrices `F i`, `F' i` (no scalar factor). -/
def SosIdentity (N r : ℕ) (F F' : Fin r → Fin N → Fin N → ℤ) : Prop :=
  sqNorms ℤ N = ∑ i, bilin (F i) * bilin (F' i)

/-- Paper `rem:pieces-count` (the sum-of-squares theorem), integer identity with an explicit
count: for `N = 2^λ` an identity with `r ≤ (4h+1)(2h+1) e^{2π√(h/3)}`, `h = h(λ)`, and also
`r ≤ 2^{√2 λ + D φ(λ)} = N^{√2+o(1)}` for an absolute `D`. -/
def ThmSumSquares : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ lam : ℕ, 1 ≤ lam →
    ∃ (r : ℕ) (F F' : Fin r → Fin (2 ^ lam) → Fin (2 ^ lam) → ℤ),
      SosIdentity (2 ^ lam) r F F' ∧ (r : ℝ) ≤ sosBound lam ∧
      (r : ℝ) ≤ (2 : ℝ) ^ (Real.sqrt 2 * lam + D * phiA3 lam)

/-- An integer identity holds over every commutative ring (in particular over every field). -/
def SosAllRings : Prop :=
  ∀ (N r : ℕ) (F F' : Fin r → Fin N → Fin N → ℤ), SosIdentity N r F F' →
    ∀ (R : Type) [CommRing R],
      sqNorms R N = ∑ i, bilin (fun x y => (F i x y : R)) * bilin (fun x y => (F' i x y : R))

/-- An integer identity with `r` products gives `(Σ X²)(Σ Y²)` over `ℂ` as a sum of `2r` squares of
bilinear forms (`σ_ℂ(N) ≤ 2r`), by `ff' = ((f+f')/2)² + (i(f-f')/2)²`. -/
def SosComplex : Prop :=
  ∀ (N r : ℕ) (F F' : Fin r → Fin N → Fin N → ℤ), SosIdentity N r F F' →
    ∃ G : Fin (2 * r) → Fin N → Fin N → ℂ, sqNorms ℂ N = ∑ i, bilin (G i) ^ 2

/-- Paper `rem:pieces-count`, all parts. -/
def RemPiecesCount : Prop := ThmSumSquares ∧ SosAllRings ∧ SosComplex

/-- The rate of the explicit bound: `sosBound λ ≤ 2^{√2 λ + D φ(λ)}`. -/
def SosBoundRate : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ lam : ℕ, 1 ≤ lam →
    sosBound lam ≤ (2 : ℝ) ^ (Real.sqrt 2 * lam + D * phiA3 lam)

/-- The sum-of-squares theorem as one quotable statement: the explicit count and its rate, the
identity over every commutative ring, and `2r` squares over `ℂ`. -/
def ThmSumSquaresPack : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ lam : ℕ, 1 ≤ lam →
    ∃ (r : ℕ) (F F' : Fin r → Fin (2 ^ lam) → Fin (2 ^ lam) → ℤ),
      (r : ℝ) ≤ sosBound lam ∧
      sosBound lam ≤ (2 : ℝ) ^ (Real.sqrt 2 * lam + D * phiA3 lam) ∧
      (∀ (R : Type) [CommRing R],
        sqNorms R (2 ^ lam) =
          ∑ i, bilin (fun x y => (F i x y : R)) * bilin (fun x y => (F' i x y : R))) ∧
      ∃ G : Fin (2 * r) → Fin (2 ^ lam) → Fin (2 ^ lam) → ℂ,
        sqNorms ℂ (2 ^ lam) = ∑ j, bilin (G j) ^ 2

/-! ## `cor:large-constraints` (operations) -/

/-- Paper `cor:large-constraints`, the number of operations (straight-line programs of
`RingCSPSpec`; reduced shapes): `N ≥ 2` Boolean variables, `Σ_j |S_j| ≤ aN`, `|S_j| ≤ N^{1-c}`. -/
def CorLargeConstraints : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ A : Alg, ∀ a c : ℝ, 1 ≤ a → 0 < c → c ≤ 1 → ∀ n : ℕ, 2 ≤ n →
    ∀ S : Shape, S.Reduced → S.n ≤ n → (∀ x, S.dom x = 2) →
      ((∑ j, (S.scope j).card : ℕ) : ℝ) ≤ a * n →
      (∀ j, ((S.scope j).card : ℝ) ≤ (n : ℝ) ^ (1 - c)) →
      ComputesWithin A S ((2 : ℝ) ^ (C * a * n / Real.sqrt (c * Real.logb 2 n)))

/-! ## Addendum (draft 1, 2026-12-12): explicit lower-order terms in the sum-of-squares count

This section was added after the statements above and does not change them. It states:
* `ThmPartLower`: an explicit lower bound for the partition function,
  `log p(n) ≥ π√(2n/3) − 2 log(n+2) − 2^12` for every `n` (`PartLower a b` with `a = 2`,
  `b = 2^12`);
* `SosPolylogOf a b`: from `PartLower a b`, the count `r ≤ polyC a b · N^{√2} · (log₂ N + 2)^{4+2√2 a}`,
  with `polyC` explicit; `ThmSumSquaresPolylog`: the case `a = 2`, `b = 2^12`, that is
  `r ≤ polyC 2 2^12 · N^{√2} · (log₂ N + 2)^{4+4√2}`.
  Deviation: the paper has the exponent `4 + 2√2` (`a = 1`); the induction planned for
  `ThmPartLower` needs slack in the exponent of `n`, so `a = 2` and `E = 4 + 4√2`.
* fallback, if `ThmPartLower` is out of reach: `ThmPartLowerWeak`, the lower bound of
  `RingCSP.Rcsp.hr_lower` with the explicit constant `D_L = 2^22`, and
  `ThmSumSquaresRateExplicit`: `r ≤ 2^{√2λ + 2^64 φ(λ)} = N^{√2 + 2^64 log₂(log₂N+2)/√log₂N}`.
All identities here are `SosIdentity`s (integer coefficients, no scalar factor), so
`SosAllRings` and `SosComplex` apply to them unchanged. -/

/-- `c = π√(2/3)`, the constant of `log p(n) ~ c√n`. -/
noncomputable def cHR : ℝ := Real.pi * Real.sqrt (2 / 3)

/-- `log p(n) ≥ c√n − a log(n + 2) − b` for every `n`. -/
def PartLower (a b : ℝ) : Prop :=
  ∀ n : ℕ, cHR * Real.sqrt n - a * Real.log (n + 2) - b ≤
    Real.log (Fintype.card (Nat.Partition n))

/-- The explicit lower bound for the partition function: `a = 2`, `b = 2^12`. -/
def ThmPartLower : Prop := PartLower 2 (2 ^ 12)

/-- `M_a = c + 2a |log(4a/c)|` (it bounds `a log(y² + 2) − (c/2) y` for `y ≥ 0`). -/
noncomputable def polyM (a : ℝ) : ℝ := cHR + 2 * a * |Real.log (4 * a / cHR)|

/-- `K = (2/c)² (b + M_a + 1)² + 2` (so that `h(λ) + 1 ≤ K (λ + 2)²`). -/
noncomputable def polyK (a b : ℝ) : ℝ := (2 / cHR) ^ 2 * (b + polyM a + 1) ^ 2 + 2

/-- The constant `C = 8 e^{c/√2 + √2 b} K^{2 + √2 a}`. -/
noncomputable def polyC (a b : ℝ) : ℝ :=
  8 * Real.exp (cHR / Real.sqrt 2 + Real.sqrt 2 * b) * polyK a b ^ (2 + Real.sqrt 2 * a)

/-- From an explicit lower bound for `p(n)`, the polylogarithmic count:
`r ≤ C · 2^{√2 λ} · (λ + 2)^{4 + 2√2 a}` with `N = 2^λ`, so `log₂ N + 2 = λ + 2`. -/
def SosPolylogOf (a b : ℝ) : Prop :=
  0 ≤ a → 0 ≤ b → PartLower a b → ∀ lam : ℕ, 1 ≤ lam →
    ∃ (r : ℕ) (F F' : Fin r → Fin (2 ^ lam) → Fin (2 ^ lam) → ℤ),
      SosIdentity (2 ^ lam) r F F' ∧
      (r : ℝ) ≤ polyC a b * (2 : ℝ) ^ (Real.sqrt 2 * lam) *
        ((lam : ℝ) + 2) ^ (4 + 2 * Real.sqrt 2 * a)

/-- The sum-of-squares theorem with an explicit polylogarithmic factor:
`r ≤ polyC 2 2^12 · N^{√2} · (log₂ N + 2)^{4 + 4√2}`. -/
def ThmSumSquaresPolylog : Prop :=
  ∀ lam : ℕ, 1 ≤ lam →
    ∃ (r : ℕ) (F F' : Fin r → Fin (2 ^ lam) → Fin (2 ^ lam) → ℤ),
      SosIdentity (2 ^ lam) r F F' ∧
      (r : ℝ) ≤ polyC 2 (2 ^ 12) * (2 : ℝ) ^ (Real.sqrt 2 * lam) *
        ((lam : ℝ) + 2) ^ (4 + 4 * Real.sqrt 2)

/-- Fallback: the lower bound of `hr_lower` with an explicit constant `D_L`. -/
def PartLowerWeak (DL : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    cHR * Real.sqrt n - DL * (n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log (n + 2)) - DL ≤
      Real.log (Fintype.card (Nat.Partition n))

/-- Fallback: `D_L = 2^22`. -/
def ThmPartLowerWeak : Prop := PartLowerWeak (2 ^ 22)

/-- Fallback: the sum-of-squares count with an explicit `D = 2^64`:
`r ≤ 2^{√2 λ + 2^64 φ(λ)}`, that is `N^{√2 + 2^64 log₂(log₂N + 2)/√log₂N}`. -/
def ThmSumSquaresRateExplicit : Prop :=
  ∀ lam : ℕ, 1 ≤ lam →
    ∃ (r : ℕ) (F F' : Fin r → Fin (2 ^ lam) → Fin (2 ^ lam) → ℤ),
      SosIdentity (2 ^ lam) r F F' ∧
      (r : ℝ) ≤ (2 : ℝ) ^ (Real.sqrt 2 * lam + 2 ^ 64 * phiA3 lam)

end RingCSPSpecA3
