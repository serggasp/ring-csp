/-
Ring CSP paper, Lean specification (statements only, no proofs).

## `cor:weighted-rate`

Paper: for integers `k ≥ 2`, `ν ≥ 1` and a commutative ring `R` with `2^ν = 0`, for a `k`-CNF
formula `F` on `n` variables and a set `C` of constraints with values in `R`, of width at most `k`
and total width `L`, `N = n + L`, the sum `Z_C(F) = Σ_{φ ⊨ F} Π_c f_c(φ|_{S_c})` can be computed in
polynomial space with `2^{O_k((N+ν) log log N/√log N)}` operations (the paper says "time").

Model (operations model of Part A, `RingCSPSpec.lean`): the algorithm is a straight-line program over
the ring (`RingCSPSpecGroup2.OInstr`: `0`, `1`, `−a`, `a + b`, `a · b` and an oracle query) whose oracle
returns the constraint values `f_c(a)`, `a` an assignment of the scope `S_c`. The program may depend
in any way on the Boolean data: `n`, the clauses of `F`, the scopes and `ν` (not on `R` or on the
values `f_c`). Its length is the number of operations. It must output `Z_C(F)` over every
commutative ring `R` (in `Type`) with `(2 : R)^ν = 0` and every choice of the values `f_c`.

Why this is not vacuous. All bookkeeping on the Boolean data is free: sparsification, the search
for the parity checks (whose numbers `X(Λ)` depend on `F` only), the profiles, the choice of the
order of operations. What is counted is the ring work, and the ring is unknown: the program cannot
inspect a value of `f_c`. `Z_C(F)` is, as a function of the `f_c`, a polynomial in up to `2^k L`
indeterminates with up to `2^n` monomials (a sum over the satisfying assignments), and the program
must compute it modulo `2^ν` with no division and no access to the coefficients; for `ν ≥ n + 1`
over `ℤ/2^ν` with all `f_c = 1` it counts the satisfying assignments of `F`. The free
bookkeeping does give one thing for nothing: the integers `X(Λ)` of Appendix D of the Anthropic
preprint, which the source computes with the same network over `ℤ/2^β`, depend on `F` alone, so
the proof only needs the existence of a list of checks with `X(Λ) = 0` and the stated sizes.

Formalised objects.
* An instance (`WRInst`): `n` variables `Fin n`; the clauses of `F`, a list of lists of literals
  `(x, b)` (`b = true` is the positive literal `x`); repeated or complementary literals, repeated
  clauses and empty clauses are allowed; the clause width is the length of the list. `m`
  constraints with scopes `scope c : Finset (Fin n)` (the width of a constraint is the size of its
  scope; all domains are Boolean; constraints may repeat; empty scopes are allowed).
* `Z` (`WRInst.Z`): `Σ_{φ : Fin n → Bool, φ ⊨ F} Π_c f_c(φ|_{S_c})` over all `2^n` assignments (the
  variables in no clause and no scope count, as in the paper's "on `n` variables").
* The bound (`wrBound`): `2^{c·(N+ν)·log₂ log₂(N+4) / √log₂(N+4)}`. The shift `N + 4` makes
  `log₂ log₂ ≥ 1` (the paper's bound is asymptotic; for bounded `N` the constant `c` covers brute
  force). `c` depends on `k` only.

## `cor:linear-constraints`, part `it:linear-rate`

Paper: for a `k`-CNF `F` on `x_1, …, x_n` and `a_{j,i} ∈ {0, …, W}` (`j ∈ [s]`), the numbers `N_v`
of satisfying assignments with `Σ_i a_{j,i} x_i = v_j` for all `j`, for all `v ∈ {0,…,nW}^s`, in
polynomial space and time `2^{O_k(n log log n/√log n)} (nW)^{O(s)}`. The proof: `Z_C(F)` over
`(ℤ/2^{n+1})[t_1,…,t_s]` truncated at degree `nW` in each indeterminate, with `ν = n + 1`.

Model: bit costs, as `RingCSPSpecProg.CorGenfunBit`. A straight-line program over `ℤ/2^{n+1}`, which may
depend on `n, s, W` and the formula `F` but not on the coefficients `a_{j,i}`: these are read
through a coefficient oracle (`linOracle`: the coefficient of `t^e` in `t^{a_{·,i}}`, `0` or `1`),
as `CorGenfunBit` reads the coefficients of the constraint values. (If the program could depend on
`a` as well, all `N_v` would be determined by the Boolean data and could be written as constants
at a cost of `(nW+1)^s · O(n^3)`: the statement would be empty.) It is run as an Algolean program
at costs
`(n + 2)^2` per multiplication and `n + 2` per other operation (the bit costs of `ℤ/2^{n+1}`, as in
`CorGenfunBit` with `N = n + 1`), and an output map from `{0,…,nW}^s` to result indices; the value
of the output register of `v` is `N_v` (which is `≤ 2^n`, so the residue is exact). The cost bound
is `2^{c·(n+1)·log₂ log₂(n+4)/√log₂(n+4)} · (nW + 2)^{c s}`, `c` depending on `k` only (the `O(s)`
of the paper is read with an absolute factor of `c`; we take it to depend on `k`, which the
paper's `O_k` allows for the first factor; this is the weaker reading for the second factor).

## Deviations from the paper

1. "Time" (the paper) is read as the number of ring operations (the paper: "operations"): the
   bookkeeping (sparsification, search for the checks, profiles, building the instances of Ring
   CSP) is not charged, and the program is non-uniform in the Boolean data. A machine-level
   statement (single-tape machine or Algolean with charged bookkeeping) is not formalised. For
   part `it:linear-rate` the ring operations are charged bit costs, but again the bookkeeping is
   free (as in `CorGenfunBit`).
2. Space is not stated in this file; the space bounds are stated in the files `RingCSPSpecSpace*.lean`.
3. The bound has `log₂(N+4)` in place of `log N` (see above), and an explicit constant `c` per
   `k` in place of `O_k`.
4. Rings are in universe 0 (as in Part A).
5. The bound of `ThmWeightedRate` is `wrBound c N ν + 2m`, `m` the number of constraints. A
   constraint with empty scope has width `0`, so `N` does not bound the number of such
   constraints; the paper treats them as constant factors (removed by the preprocessing of
   `sec:intro`), but each of them still costs a query and a multiplication. Constraints with
   nonempty scope number at most `L ≤ N`, so, up to the choice of `c`, `+2m` is equivalent to
   `+2·#{constraints with empty scope}`: it adds nothing for nonempty scopes, and it repairs the
   paper's silent use of `|C| ≤ L`, which fails for constraints with empty scope.
6. `CorLinearRate`: the exponent `c·s` of `(nW + 2)` shares the constant `c = c(k)` with the first
   factor, while the paper's `O(s)` is absolute. A form `∃ c₂, ∀ k, ∃ c₁` with the absolute
   factor `(nW+2)^{c₂ s}` (provable with `c₂ ≈ 4`) is not stated.
7. `CorLinearRate`: the oracle `linOracle` is jointly one-hot over the `s` coordinates: per
   variable it has `(W+1)^s` entries `[e = a_{·,i}]`, `e ∈ {0,…,W}^s` (the coefficient table of
   `t^{a_{·,i}}`), chosen to match the table compilation of `cor:genfun`. A per-coordinate oracle
   (`[e_j = a_{j,i}]` for each `j`) would be more literal; re-encoding it into the joint one costs
   `(W+1)^s · s` multiplications per variable, which fits the budget `(nW+2)^{cs}`.
-/
module

public import RingCSP.SpecProg

@[expose] public section

namespace RingCSPSpecWRate

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg Algolean.Algorithms

/-! ## Weighted instances -/

/-- A CNF formula on `Fin n` with constraints: the clauses (lists of literals `(x, b)`, `b = true`
for the positive literal) and `m` constraint scopes. -/
structure WRInst where
  n : ℕ
  F : List (List (Fin n × Bool))
  m : ℕ
  scope : Fin m → Finset (Fin n)

namespace WRInst

variable (I : WRInst)

/-- The assignment `φ` satisfies the formula. -/
def Sat (φ : Fin I.n → Bool) : Prop := ∀ cl ∈ I.F, ∃ l ∈ cl, φ l.1 = l.2

instance (φ : Fin I.n → Bool) : Decidable (I.Sat φ) := by unfold Sat; infer_instance

/-- Every clause has at most `k` literals. -/
def IsKCNF (k : ℕ) : Prop := ∀ cl ∈ I.F, cl.length ≤ k

/-- Every constraint has width (scope size) at most `k`. -/
def WidthLE (k : ℕ) : Prop := ∀ c, (I.scope c).card ≤ k

/-- The total width `L` of the constraints. -/
def totalWidth : ℕ := ∑ c, (I.scope c).card

/-- `N = n + L`. -/
def size : ℕ := I.n + I.totalWidth

/-- Oracle queries: a constraint and an assignment of its scope. -/
abbrev Query : Type := Σ c : Fin I.m, (I.scope c → Bool)

/-- Constraint values with values in `R`. -/
abbrev Vals (R : Type) : Type := (c : Fin I.m) → (I.scope c → Bool) → R

/-- `Z_C(F) = Σ_{φ ⊨ F} Π_c f_c(φ|_{S_c})`. -/
def Z (R : Type) [CommRing R] (f : I.Vals R) : R :=
  ∑ φ : Fin I.n → Bool, if I.Sat φ then ∏ c, f c (fun x => φ x) else 0

/-- The oracle of the values `f`. -/
def oracle {R : Type} (f : I.Vals R) : I.Query → R := fun q => f q.1 q.2

end WRInst

/-- `2^{c·(N+ν)·log₂ log₂(N+4) / √log₂(N+4)}`. -/
noncomputable def wrBound (c : ℝ) (N ν : ℕ) : ℝ :=
  (2 : ℝ) ^ (c * ((N : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) /
    Real.sqrt (Real.logb 2 ((N : ℝ) + 4)))

/-- An algorithm: a straight-line program with constraint-value queries for every instance and
every `ν`. -/
abbrev WRAlg : Type := (I : WRInst) → (ν : ℕ) → List (OInstr I.Query)

/-- The program `A I ν` has at most `T` instructions, and its last result is `Z_C(F)` over every
commutative ring with `2^ν = 0` and every choice of constraint values. -/
def WRComputesWithin (A : WRAlg) (I : WRInst) (ν : ℕ) (T : ℝ) : Prop :=
  ((A I ν).length : ℝ) ≤ T ∧
  ∀ (R : Type) [CommRing R], (2 : R) ^ ν = 0 → ∀ f : I.Vals R,
    (runO R (I.oracle f) (A I ν)).getLast? = some (I.Z R f)

/-- Paper `cor:weighted-rate` (= `thm:weighted-rate`), operations part: for every `k ≥ 2` there
are `c > 0` and an algorithm that, for every `ν ≥ 1`, every `k`-CNF formula and constraints of
width at most `k`, computes `Z_C(F)` with at most `2^{c(N+ν) log₂log₂(N+4)/√log₂(N+4)} + 2m` ring
operations and oracle queries (`m` the number of constraints), over every commutative ring with
`2^ν = 0`. -/
def ThmWeightedRate : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 0 < c ∧ ∃ A : WRAlg,
    ∀ (I : WRInst) (ν : ℕ), 1 ≤ ν → I.IsKCNF k → I.WidthLE k →
      WRComputesWithin A I ν (wrBound c I.size ν + 2 * I.m)

/-! ## `cor:linear-constraints`, part `it:linear-rate` -/

/-- A `k`-CNF formula on `Fin n` (as the clauses of `WRInst`). -/
abbrev Clauses (n : ℕ) : Type := List (List (Fin n × Bool))

/-- `N_v`: the number of satisfying assignments `φ` with `Σ_i a_{j,i} φ(x_i) = v_j` for all `j`. -/
def numV {n s W : ℕ} (F : Clauses n) (a : Fin s → Fin n → Fin (W + 1)) (v : Exps s (n * W)) : ℕ :=
  (Finset.univ.filter fun φ : Fin n → Bool =>
    (∀ cl ∈ F, ∃ l ∈ cl, φ l.1 = l.2) ∧
      ∀ j, (∑ i, if φ i then (a j i : ℕ) else 0) = (v j : ℕ)).card

/-- The bound `2^{c·(n+1)·log₂ log₂(n+4)/√log₂(n+4)} · (nW + 2)^{c s}`. -/
noncomputable def linBound (c : ℝ) (n s W : ℕ) : ℝ :=
  (2 : ℝ) ^ (c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
    Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) * ((n : ℝ) * W + 2) ^ (c * s)

/-- Coefficient queries for the weights: a variable `i` and an exponent vector `e`. -/
abbrev LinQuery (n s W : ℕ) : Type := Fin n × Exps s W

/-- The coefficient oracle of the constraint values `t_1^{a_{1,i} x_i} ⋯ t_s^{a_{s,i} x_i}` at
`x_i = 1`: the coefficient of `t^e` in `t^{a_{·,i}}`, that is `1` if `e = a_{·,i}` and `0`
otherwise (at `x_i = 0` the value is `1`, which needs no query). -/
def linOracle {n s W : ℕ} (a : Fin s → Fin n → Fin (W + 1)) (N : ℕ) :
    LinQuery n s W → ZMod (2 ^ N) :=
  fun q => if ∀ j, (q.2 j : ℕ) = a j q.1 then 1 else 0

/-- Paper `cor:linear-constraints`, part `it:linear-rate`, with bit costs: for every `k ≥ 2` there
are `c > 0`, programs over `ℤ/2^{n+1}` and output maps, depending on `n, s, W` and the formula `F`
but not on the coefficients `a`, which are read through the coefficient oracle `linOracle`, such
that, for every `k`-CNF `F` on `n` variables, all `s, W ≥ 1` and all `a_{j,i} ∈ {0,…,W}`, the
program run as an Algolean program at bit costs (`(n+2)^2` per multiplication, `n + 2` per other
operation or query) has, at the output index of every `v ∈ {0,…,nW}^s`, the residue of `N_v`
(exact, as `N_v ≤ 2^n`), at a cost of at most `2^{c(n+1) log₂log₂(n+4)/√log₂(n+4)} · (nW + 2)^{c s}`. -/
def CorLinearRate : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∃ (A : (n s W : ℕ) → Clauses n → List (OInstr (LinQuery n s W)))
      (out : (n s W : ℕ) → Clauses n → Exps s (n * W) → ℕ),
    ∀ (n s W : ℕ) (F : Clauses n) (a : Fin s → Fin n → Fin (W + 1)),
      1 ≤ s → 1 ≤ W → (∀ cl ∈ F, cl.length ≤ k) →
        let Mo := oModel (LinQuery n s W) (ZMod (2 ^ (n + 1))) (linOracle a (n + 1))
          ((n + 2) ^ 2) (n + 2)
        let P : Prog (OQ (LinQuery n s W) (ZMod (2 ^ (n + 1)))) (List (ZMod (2 ^ (n + 1)))) :=
          toProg (A n s W F)
        (∀ v : Exps s (n * W),
          (P.eval Mo).getD (out n s W F v) 0 = (numV F a v : ZMod (2 ^ (n + 1)))) ∧
        ((P.time Mo : ℕ) : ℝ) ≤ linBound c n s W

end RingCSPSpecWRate
