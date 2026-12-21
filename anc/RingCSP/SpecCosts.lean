/-
Ring CSP paper, Lean specification: `cor:costs` and `cor:linear-constraints` parts (a)
(`it:linear-sparsify`) and (c) (`it:linear-sparse`) (statements only, no proofs). Part (b)
(`it:linear-rate`) is stated elsewhere.

## `cor:costs` and `cor:linear-constraints`(a): single-tape Turing machines

Model. As `cor:wide` in `RingCSPSpecGroup3.lean`: a Cslib single-tape Turing machine, every step
counts, one machine for given `k`, `c`, `s`, `δ` (fixed before the instance); input and output are
binary words written through an injective map `enc : Bool → Γ`; the time bound is
`c' · ⌈2^{δ ·(size parameter)}⌉ · (|input| + 1)^e`.

Instances of `cor:costs` (`PInst`). As `WInst` of `RingCSPSpecGroup3.lean` (variables `0, …, n − 1`,
`n` in unary; clauses are lists of literals, repetitions allowed; a constraint has a scope of
distinct variables and a table of `2^{|scope|}` values, entry `Σ_i 2^i φ(s_i)` at `φ`), except
that a table entry is a polynomial of `ℤ[t_1, …, t_s]`, written as a list of terms
`(exponents, coefficient)` (`PVal`; the exponent list has length `s`; repeated exponent vectors
are allowed and add up). The bound `W` of the paper is part of the instance and written in unary
after `n`; `WellFormed` asks every exponent of every listed term to be at most `W` (slightly
stronger than the paper's degree at most `W`: a term with a larger exponent may not appear even if
it cancels) and every coefficient of every table polynomial (after adding up the terms) to have
absolute value at most `2^W`, as in the paper (listed terms may have larger coefficients if they
cancel). The output is `Z_C(F) = Σ_{φ ⊨ F} Π_c f_c(φ)`, written as the
list of its coefficients on the box `{0, …, D}^s`, `D = mW` (`m = |C|`; `Z_C(F)` has degree at
most `D` in each indeterminate), in the mixed-radix order of `boxExp` (index
`r = Σ_i e_i (D+1)^i`, `t_1` least significant), each coefficient as its sign bit and absolute
value (`outNats`).

Encodings (`encNats` of `RingCSPSpecUniform.lean`): `PInst.nats` = `1` written `n` times, `0`, `1`
written `W` times, `0`, `|F|`, per clause its length and `2x + [b]` per literal, `|C|`, then per
constraint its scope size, its variables, and per table entry its number of terms and per term
its `s` exponents, the sign bit of its coefficient and the absolute value.

`cor:linear-constraints`(a) (`LInst`): `n` and `W` in unary, the clauses as above, then the
`s × n` matrix `a_{j,i}` row by row (`a_{j,i} ≤ W`). Output: the numbers `N_v` for
`v ∈ {0, …, nW}^s` in the mixed-radix order (`boxVec`).

Deviations and choices.
* `W` is written in unary in the input (like `n`). The paper's time
  `O_{δ,k,c}(2^{δ(n+L)}) (n+L+W)^{O(s)}` is stated as `c' · ⌈2^{δ(n+L)}⌉ · (|input| + 1)^e`.
  The constant `c'` and the exponent `e` are chosen after `k`, `c`, `δ` and `s` (one machine per
  `s` and `δ`). So the exponent of `W` is `O_{δ,k,c,s}(1)`, not the paper's `O(s)` independent of
  `δ` (MAJOR deviation, accepted): the power of `n + L` is absorbed by `2^{δ(n+L)}`, but `W` is a
  free parameter, and this statement does not give a fixed polynomial dependence on `W` as `δ → 0`.
  The paper's `O_{δ,k,c}` constant does not depend on `s`; here `c'` does. The same holds for (a),
  with size parameter `n`, against the paper's `(nW)^{O(s)}`.
* The time is polynomial in the whole input, as for `cor:wide`; the input length includes `|F|`
  (repeated clauses count) and the written terms, not only `n + L + W`.
* Constraints with empty scope are allowed (the paper asks for nonempty scopes, which only serves
  `m ≤ L`); `W = 0` and repeated clauses, literals and terms are allowed. This only adds instances.
* Clauses may repeat literals or contain complementary ones, as in `RingCSPSpecGroup3.lean`.

## `cor:linear-constraints`(c): straight-line programs with bit costs

Model: that of `RingCSPSpecProg.CorGenfunBit` (non-uniform): for every *occurrence structure*
(`n`, `s`, `W` and the variables of every clause, `occ F`), a straight-line program over
`ℤ/2^N` (`N` chosen with the structure) with oracle queries, run as an Algolean program at bit
costs (`(N+1)^2` per multiplication, `N + 1` per other operation or query); register addressing
and writing the output are not charged. The data are queried: `inl (c, j)` gives the polarity of
literal `j` of clause `c` (`1` for a positive literal; `0` for an index out of range), and
`inr (i, e)` gives `1` if the column `(a_{1,i}, …, a_{s,i})` equals `e` and `0` otherwise (the
coefficient of `t^e` in the value `t^{a_{·,i}}` of the unary constraint on `x_i` at `x_i = 1`, as
in the proof). The program depends on the polarities and on `a` only through these queries, so it
cannot hard-wire the answer; it may depend on `n`, `s`, `W` and `occ F` in any way (for instance on
the number of empty clauses). The output register of `v` holds `N_v` (as `ZMod.val`) for every
`v ∈ {0, …, nW}^s`. Time `2^{c n/√log₂(2+n)} · (nW + 2)^{c s}` with `c` depending on the bound
`c₀` on the number of literal occurrences only (the paper: `2^{O_c(n/√log(2+n))}(nW)^{O(s)}`);
the exponent `c·s` of `nW + 2` thus uses the same `c`, which depends on `c₀`, so it is
`O_{c₀}(s)` rather than `O(s)`. Part (c) assumes `W ≥ 1` (as the paper), while `CorCosts` and (a)
allow `W = 0`.
Choice of model: the uniform layer (`RingCSPSpecUniform`) only charges the writing of a program by a
Turing machine; running a program over the truncated ring on a Turing machine would need a new
evaluator for that ring (not available), while the bit-cost model is that of `cor:genfun`, whose
program is reused here (`RingCSP.Prog.Bit.cor_genfun_bit`). Clauses must have distinct variables:
a restriction that `cor:linear-constraints` does not state (the paper's general definition of a CNF
formula, before `cor:wide`, has it; `CorCosts` and (a) allow repeated variables); it is needed for
the matrix-product form of a clause.

Statements: `CorCosts` (`cor:costs`), `CorLinearSparsify` (`cor:linear-constraints`(a)),
`CorLinearSparseBit` (`cor:linear-constraints`(c)).
-/
module

public import RingCSP.SpecGroup3

@[expose] public section

namespace RingCSPSpecCosts

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecGroup3 Algolean.Algorithms

/-! ## Common definitions -/

/-- An assignment satisfies the formula `F` (clauses as lists of literals `(x, b)`). -/
def SatF (F : List (List (ℕ × Bool))) (φ : ℕ → Bool) : Prop := ∀ cl ∈ F, ∃ l ∈ cl, φ l.1 = l.2

/-- The assignment of `0, …, n − 1` given by `φ`, extended by `false`. -/
def asgnN (n : ℕ) (φ : Fin n → Bool) : ℕ → Bool := fun x => if h : x < n then φ ⟨x, h⟩ else false

/-- The exponent vector with index `r` of the box `{0, …, D}^s` (mixed radix, `t_1` least
significant). -/
def boxVec (s D r : ℕ) : Fin s → ℕ := fun i => r / (D + 1) ^ (i : ℕ) % (D + 1)

/-- `boxVec` as a monomial exponent. -/
noncomputable def boxExp (s D r : ℕ) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm (boxVec s D r)

/-- `N_v`: the number of assignments of `x_1, …, x_n` (here `0, …, n − 1`) that satisfy `F` and
have `Σ_i a_{j,i} x_i = v_j` for every `j`. -/
noncomputable def numV (n s : ℕ) (F : List (List (ℕ × Bool))) (a : Fin s → Fin n → ℕ)
    (v : Fin s → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun φ : Fin n → Bool =>
    SatF F (asgnN n φ) ∧ ∀ j, ∑ i, a j i * (if φ i then 1 else 0) = v j).card

/-! ## `cor:costs` -/

/-- A value in `ℤ[t_1, …, t_s]`: a list of terms `(exponents, coefficient)`; entry `i` of the
exponent list is the exponent of `t_{i+1}` (missing entries read as 0). -/
abbrev PVal : Type := List (List ℕ × ℤ)

/-- The exponent vector of a list of exponents. -/
noncomputable def expV (s : ℕ) (l : List ℕ) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => l.getD i 0

/-- The polynomial of a value: the sum of its terms. -/
noncomputable def PVal.poly (s : ℕ) (p : PVal) : MvPolynomial (Fin s) ℤ :=
  (p.map fun tm => MvPolynomial.monomial (expV s tm.1) tm.2).sum

/-- A constraint with polynomial values: a scope and a table. -/
structure PConstr where
  scope : List ℕ
  table : List PVal

/-- The value of a constraint at an assignment: the entry with index `Σ_i 2^i φ(s_i)`. -/
def PConstr.val (c : PConstr) (φ : ℕ → Bool) : PVal :=
  c.table.getD (Nat.ofDigits 2 (c.scope.map fun x => if φ x then 1 else 0)) []

/-- A CNF formula on `0, …, n − 1` with polynomial-valued constraints and the bound `W`. -/
structure PInst where
  n : ℕ
  W : ℕ
  F : List (List (ℕ × Bool))
  C : List PConstr

namespace PInst

/-- Variables below `n`, scopes without repetition, tables of `2^{|scope|}` entries, every term
with `s` exponents, each at most `W`, and every coefficient of every table polynomial of absolute
value at most `2^W`. -/
def WellFormed (s : ℕ) (I : PInst) : Prop :=
  (∀ cl ∈ I.F, ∀ l ∈ cl, l.1 < I.n) ∧
  ∀ c ∈ I.C, (∀ x ∈ c.scope, x < I.n) ∧ c.scope.Nodup ∧ c.table.length = 2 ^ c.scope.length ∧
    ∀ p ∈ c.table, (∀ tm ∈ p, tm.1.length = s ∧ ∀ e ∈ tm.1, e ≤ I.W) ∧
      ∀ e, |(p.poly s).coeff e| ≤ 2 ^ I.W

/-- The total width `L`. -/
def totalWidth (I : PInst) : ℕ := (I.C.map fun c => c.scope.length).sum

/-- `Z_C(F) = Σ_{φ ⊨ F} Π_c f_c(φ)` in `ℤ[t_1, …, t_s]`. -/
noncomputable def Z (s : ℕ) (I : PInst) : MvPolynomial (Fin s) ℤ := by
  classical
  exact ∑ φ : Fin I.n → Bool,
    if SatF I.F (asgnN I.n φ) then (I.C.map fun c => (c.val (asgnN I.n φ)).poly s).prod else 0

/-- The degree bound `D = mW` of the output box. -/
def deg (I : PInst) : ℕ := I.C.length * I.W

/-- The description of the instance as a list of numbers. -/
def nats (I : PInst) : List ℕ :=
  List.replicate I.n 1 ++ [0] ++ List.replicate I.W 1 ++ [0, I.F.length] ++
    (I.F.map fun cl => cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0).flatten ++
    [I.C.length] ++
    (I.C.map fun c => c.scope.length :: c.scope ++
      (c.table.map fun p => p.length ::
        (p.map fun tm => tm.1 ++ [if tm.2 < 0 then 1 else 0, tm.2.natAbs]).flatten).flatten).flatten

/-- The output: the coefficients of `Z_C(F)` on the box `{0, …, mW}^s`, in the order of `boxExp`,
each as its sign bit (`1` for negative) and absolute value. -/
noncomputable def outNats (s : ℕ) (I : PInst) : List ℕ :=
  (List.range ((I.deg + 1) ^ s)).flatMap fun r =>
    [if (I.Z s).coeff (boxExp s I.deg r) < 0 then 1 else 0,
      ((I.Z s).coeff (boxExp s I.deg r)).natAbs]

end PInst

/-- Paper `cor:costs`: for all `k ≥ 2`, `c ≥ 1`, `s ≥ 1` and `δ > 0`, the polynomial `Z_C(F)` for
constraints of width at most `k` with values in `ℤ[t_1, …, t_s]` (degree at most `W` in each
indeterminate, coefficients of absolute value at most `2^W`) and a CNF formula `F` in which at
most `c(n + L)` clauses have more than `k` literals, in time `O(2^{δ(n + L)})` times a polynomial
in the input length (which is at least `n + L + W`; the degree of the polynomial depends on `s`). -/
def CorCosts : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ c₀ : ℕ, 1 ≤ c₀ → ∀ s : ℕ, 1 ≤ s → ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : PInst, I.WellFormed s → (∀ cc ∈ I.C, cc.scope.length ≤ k) →
        (I.F.filter fun cl => k < cl.length).length ≤ c₀ * (I.n + I.totalWidth) →
        M.OutputsWithinTime ((encNats I.nats).map enc) ((encNats (I.outNats s)).map enc)
          (c * ⌈(2 : ℝ) ^ (δ * (I.n + I.totalWidth : ℕ))⌉₊ * ((encNats I.nats).length + 1) ^ e)

/-! ## `cor:linear-constraints`(a) -/

/-- A CNF formula on `0, …, n − 1`, the bound `W` and the matrix `a` (row `j` is
`a_{j,1}, …, a_{j,n}`). -/
structure LInst where
  n : ℕ
  W : ℕ
  F : List (List (ℕ × Bool))
  a : List (List ℕ)

namespace LInst

/-- Variables below `n`; `s` rows of `n` entries, each at most `W`. -/
def WellFormed (s : ℕ) (I : LInst) : Prop :=
  (∀ cl ∈ I.F, ∀ l ∈ cl, l.1 < I.n) ∧ I.a.length = s ∧
    ∀ row ∈ I.a, row.length = I.n ∧ ∀ x ∈ row, x ≤ I.W

/-- The matrix as a function. -/
def coef (s : ℕ) (I : LInst) : Fin s → Fin I.n → ℕ := fun j i => (I.a.getD j []).getD i 0

/-- The description of the instance as a list of numbers. -/
def nats (I : LInst) : List ℕ :=
  List.replicate I.n 1 ++ [0] ++ List.replicate I.W 1 ++ [0, I.F.length] ++
    (I.F.map fun cl => cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0).flatten ++
    I.a.flatten

/-- The output: `N_v` for `v ∈ {0, …, nW}^s`, in the order of `boxVec`. -/
noncomputable def outNats (s : ℕ) (I : LInst) : List ℕ :=
  (List.range ((I.n * I.W + 1) ^ s)).map fun r =>
    numV I.n s I.F (I.coef s) (boxVec s (I.n * I.W) r)

end LInst

/-- Paper `cor:linear-constraints`(a) (`it:linear-sparsify`): for all `k ≥ 2`, `c ≥ 1`, `s ≥ 1`
and `δ > 0`, all numbers `N_v` for a CNF formula in which at most `cn` clauses have more than `k`
literals, in time `O(2^{δ n})` times a polynomial in the input length (at least `n + W`; the
degree of the polynomial depends on `s`). -/
def CorLinearSparsify : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ c₀ : ℕ, 1 ≤ c₀ → ∀ s : ℕ, 1 ≤ s → ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : LInst, I.WellFormed s →
        (I.F.filter fun cl => k < cl.length).length ≤ c₀ * I.n →
        M.OutputsWithinTime ((encNats I.nats).map enc) ((encNats (I.outNats s)).map enc)
          (c * ⌈(2 : ℝ) ^ (δ * I.n)⌉₊ * ((encNats I.nats).length + 1) ^ e)

/-! ## `cor:linear-constraints`(c) -/

/-- The occurrence structure of a formula: the variables of every clause. -/
def occ (F : List (List (ℕ × Bool))) : List (List ℕ) := F.map (List.map Prod.fst)

/-- Oracle indices: `inl (c, j)`, the polarity of literal `j` of clause `c`; `inr (i, e)`, whether
the column `a_{·,i}` is `e`. -/
abbrev LQ (n s : ℕ) : Type := (ℕ × ℕ) ⊕ (Fin n × (Fin s → ℕ))

/-- The oracle of the formula `F` and the matrix `a`. -/
noncomputable def lOracle (R : Type) [CommRing R] (n s : ℕ) (F : List (List (ℕ × Bool)))
    (a : Fin s → Fin n → ℕ) : LQ n s → R := by
  classical
  exact fun q => match q with
    | .inl (c, j) => if ((F.getD c []).getD j (0, false)).2 then 1 else 0
    | .inr (i, e) => if (fun j => a j i) = e then 1 else 0

/-- Paper `cor:linear-constraints`(c) (`it:linear-sparse`), with bit costs: for every `c₀ ≥ 1`
there are `c` and, for every occurrence structure, a modulus exponent `N`, a straight-line program
over `ℤ/2^N` with polarity and column queries and an output map, such that for every formula `F`
with this structure (variables below `n`, distinct in every clause, at most `c₀ n` literal
occurrences) and every matrix `a` with entries at most `W`, the output register of every
`v ∈ {0, …, nW}^s` holds `N_v`, at a cost of at most `2^{c n/√log₂(2 + n)} (nW + 2)^{c s}`. -/
def CorLinearSparseBit : Prop :=
  ∀ c₀ : ℕ, 1 ≤ c₀ → ∃ c : ℝ, 0 < c ∧
    ∃ (Nb : ℕ → ℕ → ℕ → List (List ℕ) → ℕ)
      (A : (n s W : ℕ) → List (List ℕ) → List (OInstr (LQ n s)))
      (out : (n s W : ℕ) → List (List ℕ) → (Fin s → ℕ) → ℕ),
    ∀ n s W : ℕ, 1 ≤ s → 1 ≤ W →
      ∀ (F : List (List (ℕ × Bool))) (a : Fin s → Fin n → ℕ),
        (∀ cl ∈ F, ∀ l ∈ cl, l.1 < n) → (∀ cl ∈ F, (cl.map Prod.fst).Nodup) →
        (F.map List.length).sum ≤ c₀ * n → (∀ j i, a j i ≤ W) →
        let N := Nb n s W (occ F)
        let Mo := oModel (LQ n s) (ZMod (2 ^ N)) (lOracle (ZMod (2 ^ N)) n s F a)
          ((N + 1) ^ 2) (N + 1)
        let P : Prog (OQ (LQ n s) (ZMod (2 ^ N))) (List (ZMod (2 ^ N))) :=
          toProg (A n s W (occ F))
        (∀ v : Fin s → ℕ, (∀ j, v j ≤ n * W) →
          ((P.eval Mo).getD (out n s W (occ F) v) 0).val = numV n s F a v) ∧
        ((P.time Mo : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (c * n / Real.sqrt (Real.logb 2 (2 + n))) * ((n * W + 2 : ℕ) : ℝ) ^ (c * s)

end RingCSPSpecCosts
