/-
Ring CSP paper, Lean specification: the space clauses of `prop:space` that `RingCSPSpecSpace`,
`RingCSPSpecSpace2` and `RingCSPSpecSpace3` do not state (statements only, no proofs).

## What `prop:space` says

"The algorithms of the following statements use space polynomial in the input size and in the bit
length of an element of the ring over which they compute: [...] `cor:small-width`,
`cor:large-constraints`, `cor:genfun`, [...] `cor:costs`, `cor:linear-constraints` [...]; the space
of `thm:circuits` is derived after its proof." Over an arbitrary ring an element counts as one
unit; over `ℤ/2^ν`, the truncated rings `𝕋^s_{ν,D}` and `(ℤ/2^N)[t]/(φ)` it counts with its bit
length; the input, the output and the evaluations of constraint functions are not counted. After
`thm:circuits`: part `it:circ-exact` uses space `poly(n, m, 4^k, b)`, part `it:circ-approx` space
`poly(n, m, 4^k, log(1/ε))` in addition to that of the approximations.

## What is stated here, in the model of each time statement

Every statement `XSpace` repeats the time statement `X` of its specification file (same
quantifiers, same time bound) and adds a space bound for the same object.

* Register programs (the model of `RingCSPSpecSpace`; a ring element is one unit): `cor:small-width`
  items `it:sw-bounded` (`CorBoundedSpace`), `it:sw-tensor` (`CorTensorSpace`),
  `it:sw-structured` (`CorStructuredSpace`); `cor:large-constraints`
  (`CorLargeConstraintsSpace`); `cor:genfun` at unit cost (`CorGenfunSpace`). Their time
  statements (`RingCSPSpecGroup2`, `RingCSPSpecA3`) are about straight-line programs, which append every
  result to a growing list and so have no space bound below their length; the register program is
  the object that has both bounds (deviation 1).
* Register programs at bit costs (the model of `RingCSPSpecSpace2.CorLinearRateSpace`): `cor:genfun`
  with bit costs (`CorGenfunBitSpace`, time statement `RingCSPSpecProg.CorGenfunBit`) and
  `cor:linear-constraints` item `it:linear-sparse` (`CorLinearSparseBitSpace`, time statement
  `RingCSPSpecCosts.CorLinearSparseBit`): the time is `rBitCost` (`(N+1)^2` per multiplication, `N + 1`
  per other instruction or query), the space is `(N + 1) · rNumRegs` bits.
* Single-tape Turing machines (`RingCSPSpecSpace2.OutputsWithinTimeSpace`: one run, every tape cell
  counted): `cor:costs` (`CorCostsSpace`), the sparsification form of `cor:linear-constraints`
  (`CorLinearSparsifySpace`, see deviation 6), and `thm:circuits` (`CircExactSpace`,
  `CircApproxSpace`).
* `ImpliesSpace4` (a proof target): every statement here implies the time statement it extends.
  For the machines, drop the space conjunct. For the register programs, translate the register
  program into a straight-line program (`RingCSPSpecSpace2`'s header, "Translation"): one appended
  instruction, absorbed by a larger constant; for the bit-cost statements the output map points
  at the last writes, and nothing is appended. Once the time statements are theorems this target
  has no content as a proposition; it is a sanity check of the translation, not evidence.

## Deviations from the paper

1. Register statements are about register programs, not about the straight-line programs of the
   time proofs (`RingCSPSpecSpace`, deviation 3; `RingCSPSpecSpace2`, deviation 4). As in `RingCSPSpecSpace`,
   the bookkeeping of the algorithm and integer constants are program text and are not charged,
   and a polynomial register bound is close to automatic for tree-shaped programs: the content of
   the register statements is mainly that the time bounds hold with every recomputation counted
   (no table of intermediate results is kept). The paper's work space (current assignments, the
   maps `σ`, `π`, the depth-first stack) is formalised only in the machine statements
   (`CorCostsSpace`, `CorLinearSparsifySpace`, `CircExactSpace`, `CircApproxSpace`); the register
   and bit-cost statements are the no-sharing form of the time bounds. In the bit-cost statements
   the program text and the tables `out`, `Nb` are not counted either (output registers are).
2. "Polynomial in the input size" is read, for the register statements, as polynomial in the
   size parameter of the time bound: the total width `L` (`it:sw-bounded`,
   `cor:large-constraints`, `cor:genfun`), `w(X)` (`it:sw-tensor`; `L = 2 w(X)` there), and
   `L log₂ p` for the bond dimension `p` (`it:sw-structured`, the total width of the expanded
   instance up to the factor `3`). `L` and `w(X)` are at most the input size, since a constraint `c`
   has a table of `2^{w(c)}` entries. `L log₂ p` is not always: outer bonds have size 1, so an
   arity-1 constraint has `d` factor entries whatever `p` is, and with all arities 1 and `p` huge
   the bound is the paper's time parameter but not polynomial in the input size. Space is `a · (P + 1)^e` registers, the constants `a, e` existential and
   independent of the instance.
3. Bit-cost statements: the space is the number of registers times `N + 1` bits, the bit charge
   of a register in the time model. For `cor:genfun` the bound is `(L + W + 2)^{c s}`, with the
   `c` of the time bound: the paper's proof of `prop:space` bounds an element of
   `𝕋^s_{N,mW}` by `N(mW+1)^s = (L+W)^{O(s)}` bits. For `it:linear-sparse` the bound is
   `(n + 2)^c (nW + 2)^{c s}`, `c` depending on the bound `c₀` on the literal occurrences, as the
   time bound (the paper: `𝕋^s_{n+1,nW}`, `(n+1)(nW+1)^s` bits).
4. Machine statements count every tape cell, the input and the output included (as
   `RingCSPSpecSpace2`). The space bounds have the form `c · (P + 1)^e` with the constants `c, e` of the
   time bound (both existential, so this is no restriction). `cor:costs` and its sparsification
   form: `P = |input|`, as in their time statements (`W` is written in unary in the input; the
   paper's `(n + L + W)^{O(s)}`); the exponent depends on `k, c₀, s, δ`, the major deviation of
   `RingCSPSpecCosts` (in the paper's space bound `δ` and `k` enter only the constant).
5. `thm:circuits`: part `it:circ-exact` with space `c (n + m + 4^k + b + 1)^e` (the paper's
   `poly(n, m, 4^k, b)`; `c, e` chosen after `φ`, as the time constants); part `it:circ-approx`
   with space `c (n + m + 4^k + p + 1)^e`, the precision `p` of the supplied rounded entries in
   place of `log(1/ε)` (as in `RingCSPSpecCircuits`, where `p ≥ s + ⌈log₂ m⌉ + k + 3` and `ε = 2^{-s}`);
   the approximations are part of the input, so "in addition to the space of the approximations"
   is the input. The proof replaces the machine of `RingCSP.Circ` (whose interpreter stores the
   whole emitted program, of length `2^{Θ(km/√log m)}`) by the streaming evaluator of the
   segment variant (`RingCSP.UnifSeg`, as in `RingCSPSpecSpace2` tier B), with the same Kronecker
   packing into `ℤ/2^{K(D+1)}` (deviation C-1 of `RingCSP.Circ`). Since `p` is written in binary
   and rounded entries near 0 are short, the bound in `p` is polynomial in the input length only
   when the entries have `Θ(p)` bits; it matches the pseudo-polynomial dependence on `p` of the
   time statement `CircApprox`. In `CircExactSpace` the machine comes before `k, b`, so the bound
   binds at the least valid `k, b`.
6. `CorLinearSparsifySpace` states the space of `RingCSPSpecCosts.CorLinearSparsify`, which the
   revised paper no longer states as an item of `cor:linear-constraints` but as the remark after
   it ("`cor:costs` with the same `𝒞` computes all numbers `N_v`"); `prop:space` covers it through
   `cor:costs`.
7. Not stated with space: the query-program versions of `RingCSPSpecProg` (`CorBoundedP`,
   `CorTensorP`, `CorStructuredP`; they read the same straight-line programs through Algolean,
   so the register statements here give programs for them through the same translation), and the
   uniform versions of `RingCSPSpecUniform` (`CorBoundedU`, `CorTensorU`, `CorStructuredU`), whose
   statements are about the machine that writes the program; the paper does not count the
   writing of a program as a separate algorithm. Also not stated separately: item
   `it:genfun-costs` of `cor:genfun`, and `cor:value`.
-/
module

public import RingCSP.SpecSpace2
public import RingCSP.SpecA3
public import RingCSP.SpecCosts
public import RingCSP.SpecCircuits

@[expose] public section

namespace RingCSPSpecSpace4

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecSpace RingCSPSpecSpace2

/-! ## `cor:small-width` (register programs) -/

/-- `cor:small-width`(`it:sw-bounded`) in polynomial space: the time bound of
`RingCSPSpecGroup2.CorBounded` and `a (L + 1)^e` registers, for the same register program. -/
def CorBoundedSpace : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ (a e : ℕ) (A : RAlg), ∀ (r d : ℕ), 1 ≤ r → 2 ≤ d → ∀ S : Shape, S.Reduced →
    (∀ k, (S.scope k).card ≤ r) → (∀ x, S.dom x ≤ d) →
    RComputesWithin A S
      ((2 : ℝ) ^ (c * S.m * r * Real.logb 2 d / Real.sqrt (Real.logb 2 (2 + S.m))))
      ((a : ℝ) * (S.totalWidth + 1) ^ e)

/-- `cor:small-width`(`it:sw-tensor`) in polynomial space: the time bound of
`RingCSPSpecGroup2.CorTensor` and `a (w(X) + 1)^e` registers. -/
def CorTensorSpace : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ (a e : ℕ) (A : RAlg), ∀ S : Shape, S.Reduced → ReadTwice S →
    RComputesWithin A S
      ((2 : ℝ) ^ (c * varWidth S / Real.sqrt (Real.logb 2 (2 + varWidth S / S.maxWidth))))
      ((a : ℝ) * (varWidth S + 1) ^ e)

/-- A register algorithm for matrix-product instances: a register program querying the factors,
for every such shape. -/
abbrev MPSRAlg : Type := (M : MPSShape) → List (RInstr M.Query)

/-- `cor:small-width`(`it:sw-structured`) in polynomial space: the time bound of
`RingCSPSpecGroup2.CorStructured` and `a (L log₂ p + 1)^e` registers; register `0` holds the partition
function at the end, over every commutative ring and all factors. -/
def CorStructuredSpace : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ (a e : ℕ) (A : MPSRAlg), ∀ (M : MPSShape) (d : ℕ), 2 ≤ M.p → 2 ≤ d →
    M.S.Reduced → (∀ x, M.S.dom x ≤ d) →
    RProgWithin (A M) (fun R _ h => M.partitionFn R h)
      ((2 : ℝ) ^ (c * M.S.totalWidth * Real.logb 2 M.p /
        Real.sqrt (Real.logb 2 (2 + M.S.totalWidth * Real.logb 2 M.p /
          Real.logb 2 (d * M.p ^ 2)))))
      ((a : ℝ) * (M.S.totalWidth * Real.logb 2 M.p + 1) ^ e)

/-! ## `cor:large-constraints` (register programs) -/

/-- `cor:large-constraints` in polynomial space: the time bound of
`RingCSPSpecA3.CorLargeConstraints` and `a' (L + 1)^e` registers (`a'`, `e` absolute). -/
def CorLargeConstraintsSpace : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ (a' e : ℕ) (A : RAlg), ∀ a c : ℝ, 1 ≤ a → 0 < c → c ≤ 1 →
    ∀ n : ℕ, 2 ≤ n → ∀ S : Shape, S.Reduced → S.n ≤ n → (∀ x, S.dom x = 2) →
      ((∑ j, (S.scope j).card : ℕ) : ℝ) ≤ a * n →
      (∀ j, ((S.scope j).card : ℝ) ≤ (n : ℝ) ^ (1 - c)) →
      RComputesWithin A S ((2 : ℝ) ^ (C * a * n / Real.sqrt (c * Real.logb 2 n)))
        ((a' : ℝ) * (S.totalWidth + 1) ^ e)

/-! ## `cor:genfun` -/

/-- `cor:genfun` (unit costs) in polynomial space: `RingCSPSpecGroup2.CorGenfun` for a register
program with `a (L + 1)^e` registers; part (4) reads register `0` of the run over the truncated
ring. -/
def CorGenfunSpace : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ (a e : ℕ) (A : RAlg), ∀ S : Shape, S.Reduced →
    RComputesWithin A S
      ((2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))))
      ((a : ℝ) * (S.totalWidth + 1) ^ e) ∧
    ∀ s W : ℕ, 1 ≤ s → 1 ≤ W →
      (∀ f : Fns S (MvPolynomial (Fin s) ℤ), Bounded S s W f →
        RingCSPSpec.partitionFn S _ f ∈ Box s (S.m * W) (2 ^ (genN S s W - 1))) ∧
      Set.InjOn (truncMap s (genN S s W) (S.m * W)) (Box s (S.m * W) (2 ^ (genN S s W - 1))) ∧
      (∀ f : Fns S (MvPolynomial (Fin s) ℤ), Bounded S s W f →
        ∀ P ∈ Box s (S.m * W) (2 ^ (genN S s W - 1)),
          rrun (fun q : SQuery S => truncMap s (genN S s W) (S.m * W) (f q.1 q.2)) (A S) 0
            = truncMap s (genN S s W) (S.m * W) P →
          P = RingCSPSpec.partitionFn S _ f)

/-- `cor:genfun` with bit costs, in polynomial space: register programs over `ℤ/2^N`
(`N = genN S s W`, `D = mW`) with coefficient queries and an output map from exponents to
registers; the signed lifts of the output registers are the coefficients of the partition
function; the bit cost (`rBitCost`, the charges of `RingCSPSpecProg.CorGenfunBit`) is at most
`2^{c L/√log₂(2 + L/B)} (L + W + 2)^{c s}`, and the registers hold at most `(L + W + 2)^{c s}`
bits (`N + 1` per register), with the same `c` (deviation 3). -/
def CorGenfunBitSpace : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∃ (A : (S : Shape) → (s W : ℕ) → List (RInstr (CoefIdx S s (S.m * W))))
      (out : (S : Shape) → (s W : ℕ) → Exps s (S.m * W) → ℕ),
    ∀ S : Shape, S.Reduced → ∀ s W : ℕ, 1 ≤ s → 1 ≤ W →
      ∀ f : Fns S (MvPolynomial (Fin s) ℤ), Bounded S s W f →
        decode (fun e => rrun (coefOracle S s (genN S s W) (S.m * W) f) (A S s W) (out S s W e))
            = RingCSPSpec.partitionFn S _ f ∧
        ((rBitCost ((genN S s W + 1) ^ 2) (genN S s W + 1) (A S s W) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) *
            (S.totalWidth + W + 2) ^ (c * s) ∧
        (((genN S s W + 1) * rNumRegs (A S s W) : ℕ) : ℝ) ≤ (S.totalWidth + W + 2) ^ (c * s)

/-! ## `cor:costs` and the sparsification form of `cor:linear-constraints` (single-tape) -/

section Costs

open RingCSPSpecCosts

/-- `cor:costs` in polynomial space: `RingCSPSpecCosts.CorCosts` for one run of the same machine,
with space `c (|input| + 1)^e` (deviation 4). -/
def CorCostsSpace : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ c₀ : ℕ, 1 ≤ c₀ → ∀ s : ℕ, 1 ≤ s → ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : PInst, I.WellFormed s → (∀ cc ∈ I.C, cc.scope.length ≤ k) →
        (I.F.filter fun cl => k < cl.length).length ≤ c₀ * (I.n + I.totalWidth) →
        OutputsWithinTimeSpace M ((encNats I.nats).map enc) ((encNats (I.outNats s)).map enc)
          (c * ⌈(2 : ℝ) ^ (δ * (I.n + I.totalWidth : ℕ))⌉₊ * ((encNats I.nats).length + 1) ^ e)
          (c * ((encNats I.nats).length + 1) ^ e)

/-- `RingCSPSpecCosts.CorLinearSparsify` (the remark after `cor:linear-constraints`, deviation 6) in
polynomial space, for one run of the same machine, space `c (|input| + 1)^e`. -/
def CorLinearSparsifySpace : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ c₀ : ℕ, 1 ≤ c₀ → ∀ s : ℕ, 1 ≤ s → ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ I : LInst, I.WellFormed s →
        (I.F.filter fun cl => k < cl.length).length ≤ c₀ * I.n →
        OutputsWithinTimeSpace M ((encNats I.nats).map enc) ((encNats (I.outNats s)).map enc)
          (c * ⌈(2 : ℝ) ^ (δ * I.n)⌉₊ * ((encNats I.nats).length + 1) ^ e)
          (c * ((encNats I.nats).length + 1) ^ e)

/-! ## `cor:linear-constraints`(`it:linear-sparse`) (register programs at bit costs) -/

/-- `cor:linear-constraints`(`it:linear-sparse`) with bit costs, in polynomial space:
`RingCSPSpecCosts.CorLinearSparseBit` for register programs over `ℤ/2^N` with polarity and column
queries (`lOracle`) and an output map to registers, and at most `(n + 2)^c (nW + 2)^{c s}` bits of
registers (`N + 1` bits each), with the same `c` (deviation 3). -/
def CorLinearSparseBitSpace : Prop :=
  ∀ c₀ : ℕ, 1 ≤ c₀ → ∃ c : ℝ, 0 < c ∧
    ∃ (Nb : ℕ → ℕ → ℕ → List (List ℕ) → ℕ)
      (A : (n s W : ℕ) → List (List ℕ) → List (RInstr (LQ n s)))
      (out : (n s W : ℕ) → List (List ℕ) → (Fin s → ℕ) → ℕ),
    ∀ n s W : ℕ, 1 ≤ s → 1 ≤ W →
      ∀ (F : List (List (ℕ × Bool))) (a : Fin s → Fin n → ℕ),
        (∀ cl ∈ F, ∀ l ∈ cl, l.1 < n) → (∀ cl ∈ F, (cl.map Prod.fst).Nodup) →
        (F.map List.length).sum ≤ c₀ * n → (∀ j i, a j i ≤ W) →
        (∀ v : Fin s → ℕ, (∀ j, v j ≤ n * W) →
          (rrun (lOracle (ZMod (2 ^ Nb n s W (occ F))) n s F a) (A n s W (occ F))
            (out n s W (occ F) v)).val = numV n s F a v) ∧
        ((rBitCost ((Nb n s W (occ F) + 1) ^ 2) (Nb n s W (occ F) + 1) (A n s W (occ F)) : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ (c * n / Real.sqrt (Real.logb 2 (2 + n))) * ((n * W + 2 : ℕ) : ℝ) ^ (c * s) ∧
        (((Nb n s W (occ F) + 1) * rNumRegs (A n s W (occ F)) : ℕ) : ℝ) ≤
          ((n : ℝ) + 2) ^ c * ((n * W + 2 : ℕ) : ℝ) ^ (c * s)

end Costs

/-! ## `thm:circuits` (single-tape) -/

section Circuits

open RingCSPSpecCircuits

/-- `thm:circuits`(`it:circ-exact`) in polynomial space: `RingCSPSpecCircuits.CircExact` for one run of
the same machine, with space `c (n + m + 4^k + b + 1)^e` (deviation 5). -/
def CircExactSpace : Prop :=
  ∀ φ : Polynomial ℤ, φ.Monic → 1 ≤ φ.natDegree →
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
        (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
        Function.Injective enc ∧
        ∀ (C : Circ (List ℚ)) (k b : ℕ), C.Shape → CoordsLen φ.natDegree C →
          1 ≤ k → C.ArityLE k → 1 ≤ C.m → 1 ≤ b → HeightLE b C →
          ∃ (N : List ℤ) (D : ℕ), 1 ≤ D ∧ N.length = φ.natDegree ∧
            ofFrac φ N D = amp (C.map (ofCoords φ)) ∧
            OutputsWithinTimeSpace M ((exactInput C).map enc) ((exactOutput N D).map enc)
              (exactBound c₀ c e k b C) (c * (C.n + C.m + 4 ^ k + b + 1) ^ e)

/-- `thm:circuits`(`it:circ-approx`) in polynomial space: `RingCSPSpecCircuits.CircApprox` for one run
of the same machine, with space `c (n + m + 4^k + p + 1)^e` (deviation 5). -/
def CircApproxSpace : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ (T : Circ ℂ) (A : Circ (ℤ × ℤ)) (k s p : ℕ), T.Shape → 1 ≤ k → T.ArityLE k →
        1 ≤ T.m → (∀ g ∈ T.gates, IsContraction g) → s + Nat.clog 2 T.m + k + 3 ≤ p →
        Approximates p T A →
        ∃ (N₁ N₂ : ℤ) (D : ℕ), 1 ≤ D ∧ ‖gaussVal N₁ N₂ D - amp T‖ ≤ ((2 : ℝ) ^ s)⁻¹ ∧
          OutputsWithinTimeSpace M ((approxInput s p A).map enc) ((gaussOutput N₁ N₂ D).map enc)
            (approxBound c₀ c e k p A) (c * (A.n + A.m + 4 ^ k + p + 1) ^ e)

/-- `thm:circuits` in polynomial space: both parts. -/
def ThmCircuitsSpace : Prop := CircExactSpace ∧ CircApproxSpace

end Circuits

/-! ## The space statements extend the time statements (proof target) -/

/-- Every statement of this file implies the time statement it extends (see the header). -/
def ImpliesSpace4 : Prop :=
  (CorBoundedSpace → CorBounded) ∧ (CorTensorSpace → CorTensor) ∧
    (CorStructuredSpace → CorStructured) ∧
    (CorLargeConstraintsSpace → RingCSPSpecA3.CorLargeConstraints) ∧
    (CorGenfunSpace → CorGenfun) ∧ (CorGenfunBitSpace → CorGenfunBit) ∧
    (CorCostsSpace → RingCSPSpecCosts.CorCosts) ∧
    (CorLinearSparsifySpace → RingCSPSpecCosts.CorLinearSparsify) ∧
    (CorLinearSparseBitSpace → RingCSPSpecCosts.CorLinearSparseBit) ∧
    (CircExactSpace → RingCSPSpecCircuits.CircExact) ∧ (CircApproxSpace → RingCSPSpecCircuits.CircApprox)

end RingCSPSpecSpace4
