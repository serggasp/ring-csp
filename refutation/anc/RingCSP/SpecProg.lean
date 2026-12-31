/-
Ring CSP paper, Lean specification: the Ring CSP results as Algolean query programs (statements
only, no proofs).

Model. Algolean's `Prog Q α` is a free monad: between two queries a program may run any Lean
function of the results, at no cost. So a statement "some `Prog` computes `Z` with few queries" is
empty: read all table entries, then return `Z` (draft 1 had this flaw). Here the algorithms are
straight-line programs (as in Part A, and `OInstr` of `RingCSPSpecGroup2.lean`), and `toProg` turns a
straight-line program into an Algolean program with one query per instruction: the ring
operations `0, 1, −a, a + b, a · b` and the oracle (the evaluation of a constraint function, a
factor entry, or a coefficient). Running it with `oModel` counts the queries with the given costs;
`Prog.time` is then the cost of the straight-line program. The ring-query statements are thus the
straight-line statements of Part A and `RingCSPSpecGroup2.lean` read through Algolean's cost model.
Bit costs (`cor:genfun`): a straight-line program over `ℤ/2^N` whose oracle reads coefficients of
constraint values, with costs `N + 1` for constants, negation, addition and reading, and `(N + 1)^2`
for a multiplication; its output is a table of registers whose signed lifts are the coefficients
of the partition function. Programs may depend on the shape in any way (uniformity:
`RingCSPSpecUniform.lean`). As in Part A, all statements are for `Shape.Reduced` shapes.
`cor:value` (with linear-time preprocessing) is not stated here; it needs a model with branching
and charged bookkeeping, and is left to a later specification.
-/
module

public import RingCSP.SpecGroup2
public import Algolean.QueryModel

@[expose] public section

namespace RingCSPSpecProg

open RingCSPSpec RingCSPSpecGroup2 Algolean.Algorithms

/-! ## Oracle ring queries and the translation of straight-line programs -/

/-- Queries: ring operations on `R` and an oracle indexed by `Q`. -/
inductive OQ (Q R : Type) : Type → Type where
  | zero : OQ Q R R
  | one : OQ Q R R
  | neg (a : R) : OQ Q R R
  | add (a b : R) : OQ Q R R
  | mul (a b : R) : OQ Q R R
  | query (q : Q) : OQ Q R R

/-- The model: the ring `R`, the oracle `h`; a multiplication costs `cm`, every other query `co`. -/
def oModel (Q R : Type) [CommRing R] (h : Q → R) (cm co : ℕ) : Model (OQ Q R) ℕ where
  evalQuery
    | .zero => 0
    | .one => 1
    | .neg a => -a
    | .add a b => a + b
    | .mul a b => a * b
    | .query q => h q
  cost
    | .mul _ _ => cm
    | _ => co

/-- The query of one instruction, given the earlier results (a missing operand reads as 0). -/
def instrQ {Q R : Type} [CommRing R] (regs : List R) : OInstr Q → OQ Q R R
  | .zero => .zero
  | .one => .one
  | .neg i => .neg (regs.getD i 0)
  | .add i j => .add (regs.getD i 0) (regs.getD j 0)
  | .mul i j => .mul (regs.getD i 0) (regs.getD j 0)
  | .query q => .query q

/-- The Algolean program of a straight-line program: one query per instruction; it returns all
results. -/
def toProgFrom {Q R : Type} [CommRing R] : List R → List (OInstr Q) → Prog (OQ Q R) (List R)
  | regs, [] => pure regs
  | regs, ins :: P => Cslib.FreeM.liftBind (instrQ regs ins) fun v => toProgFrom (regs ++ [v]) P

/-- The Algolean program of a straight-line program, started with no results. -/
def toProg {Q R : Type} [CommRing R] (P : List (OInstr Q)) : Prog (OQ Q R) (List R) :=
  toProgFrom [] P

/-! ## Ring queries for Ring CSP instances -/

/-- Oracle indices for a shape: a constraint and an assignment of its scope. -/
abbrev EvalIdx (S : Shape) : Type := Σ c : Fin S.m, S.Assign (S.scope c)

/-- A straight-line program of Part A as a program with oracle queries. -/
def ofInstr (S : Shape) : Instr S → OInstr (EvalIdx S)
  | .zero => .zero
  | .one => .one
  | .neg i => .neg i
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .eval c y => .query ⟨c, y⟩

/-- The Algolean program of `A` for `S`, run with the ring `R` and the constraint functions `f`
at cost 1 per query, returns the partition function as its last result, at cost at most `T`. -/
def PComputesWithin (A : Alg) (S : Shape) (T : ℝ) : Prop :=
  ∀ (R : Type) [CommRing R] (f : Fns S R),
    let M := oModel (EvalIdx S) R (fun q => f q.1 q.2) 1 1
    let P : Prog (OQ (EvalIdx S) R) (List R) := toProg ((A S).map (ofInstr S))
    (P.eval M).getLast? = some (partitionFn S R f) ∧ ((P.time M : ℕ) : ℝ) ≤ T

/-- Paper `thm:rcsp` with ring queries. -/
def ThmRcspP : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∃ A : Alg, ∀ S : Shape, S.Reduced →
    PComputesWithin A S (C ^ S.maxWidth * (2 : ℝ) ^ (ε * S.totalWidth))

/-- Paper `prop:rcsp-rate` with ring queries. -/
def ThmRcspRateP : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : Alg, ∀ S : Shape, S.Reduced →
    PComputesWithin A S
      ((2 : ℝ) ^ (c * S.totalWidth /
        (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) ^ ((1 : ℝ) / 61)))

/-- Paper `thm:rcsp-sqrt` with ring queries. -/
def ThmRcspSqrtP : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : Alg, ∀ S : Shape, S.Reduced →
    PComputesWithin A S
      ((2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))))

/-- Paper `cor:bounded` with ring queries. -/
def CorBoundedP : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : Alg, ∀ (r d : ℕ), 1 ≤ r → 2 ≤ d → ∀ S : Shape, S.Reduced →
    (∀ k, (S.scope k).card ≤ r) → (∀ x, S.dom x ≤ d) →
    PComputesWithin A S
      ((2 : ℝ) ^ (c * S.m * r * Real.logb 2 d / Real.sqrt (Real.logb 2 (2 + S.m))))

/-- Paper `cor:tensor` with ring queries. -/
def CorTensorP : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : Alg, ∀ S : Shape, S.Reduced → ReadTwice S →
    PComputesWithin A S
      ((2 : ℝ) ^ (c * varWidth S / Real.sqrt (Real.logb 2 (2 + varWidth S / S.maxWidth))))

/-- Paper `cor:structured` with ring queries: the oracle gives the entries of the factors. -/
def CorStructuredP : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : MPSAlg,
    ∀ (M : MPSShape) (d : ℕ), 2 ≤ M.p → 2 ≤ d → M.S.Reduced → (∀ x, M.S.dom x ≤ d) →
    ∀ (R : Type) [CommRing R] (h : M.Query → R),
      let Mo := oModel M.Query R h 1 1
      let P : Prog (OQ M.Query R) (List R) := toProg (A M)
      (P.eval Mo).getLast? = some (M.partitionFn R h) ∧
      ((P.time Mo : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (c * M.S.totalWidth * Real.logb 2 M.p /
          Real.sqrt (Real.logb 2 (2 + M.S.totalWidth * Real.logb 2 M.p /
            Real.logb 2 (d * M.p ^ 2))))

/-! ## Bit costs: `cor:genfun` -/

/-- Exponent vectors of the truncated ring: each exponent at most `D`. -/
abbrev Exps (s D : ℕ) : Type := Fin s → Fin (D + 1)

/-- The exponent vector `e` as a monomial exponent. -/
noncomputable def expOf {s D : ℕ} (e : Exps s D) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

/-- Oracle indices for coefficients: a constraint, an assignment of its scope, an exponent. -/
abbrev CoefIdx (S : Shape) (s D : ℕ) : Type := Σ c : Fin S.m, S.Assign (S.scope c) × Exps s D

/-- The coefficient oracle: the coefficient of `t^e` in `f_c(y)`, reduced modulo `2^N`. -/
noncomputable def coefOracle (S : Shape) (s N D : ℕ) (f : Fns S (MvPolynomial (Fin s) ℤ)) :
    CoefIdx S s D → ZMod (2 ^ N) :=
  fun q => (((f q.1 q.2.1).coeff (expOf q.2.2) : ℤ) : ZMod (2 ^ N))

/-- The polynomial with the signed lifts (in `(-2^{N-1}, 2^{N-1}]`) of a table of residues as
coefficients. -/
noncomputable def decode {s N D : ℕ} (t : Exps s D → ZMod (2 ^ N)) : MvPolynomial (Fin s) ℤ :=
  ∑ e : Exps s D, MvPolynomial.monomial (expOf e) ((t e).valMinAbs)

/-- Paper `cor:genfun` with bit costs. For every reduced shape and all `s, W ≥ 1`, with
`N = genN S s W` and `D = mW`: a straight-line program over `ℤ/2^N` with coefficient queries, run
as an Algolean program at bit costs (`(N+1)^2` per multiplication, `N + 1` per other query), and
an output map `out` from exponents to result indices, such that the signed lifts of the output
table are the coefficients of the partition function over `ℤ[t_1,…,t_s]`, at a cost of at most
`2^{c L/√log₂(2 + L/B)} · (L + W + 2)^{c s}`. Register addressing and writing the output are not
charged (non-uniform model); reading a coefficient reduced modulo `2^N` costs `N + 1`. -/
def CorGenfunBit : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∃ (A : (S : Shape) → (s W : ℕ) → List (OInstr (CoefIdx S s (S.m * W))))
      (out : (S : Shape) → (s W : ℕ) → Exps s (S.m * W) → ℕ),
    ∀ S : Shape, S.Reduced → ∀ s W : ℕ, 1 ≤ s → 1 ≤ W →
      ∀ f : Fns S (MvPolynomial (Fin s) ℤ), Bounded S s W f →
        let N := genN S s W
        let Mo := oModel (CoefIdx S s (S.m * W)) (ZMod (2 ^ N))
          (coefOracle S s N (S.m * W) f) ((N + 1) ^ 2) (N + 1)
        let P : Prog (OQ (CoefIdx S s (S.m * W)) (ZMod (2 ^ N))) (List (ZMod (2 ^ N))) :=
          toProg (A S s W)
        decode (fun e => (P.eval Mo).getD (out S s W e) 0) = RingCSPSpec.partitionFn S _ f ∧
        ((P.time Mo : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) *
            (S.totalWidth + W + 2) ^ (c * s)

end RingCSPSpecProg
