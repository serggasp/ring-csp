/-
Ring CSP paper, Lean specification of four further corollaries (statements only, no proofs).

Statements: `cor:bounded`, `cor:genfun`, `cor:tensor`, `cor:structured`, in the single-algorithm
forms with the rate of `thm:rcsp-sqrt`. As in Part A, all statements are for `Shape.Reduced`
shapes (for `cor:structured` the reduction is assumed done on the matrix-product factors). The
bounds use `B = maxWidth` itself; since they increase with `B`, this is the strongest form. All three are in the straight-line-program model of Part A of
`RingCSPSpec.lean` (cost = number of instructions; ring operations and oracle queries cost one each;
the program may depend on the shape in any way). `RingCSPSpec.lean` is not changed; this file imports
it. The development proves every `Prop` defined below, with only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

* `cor:bounded`: one algorithm and one constant for all `r`, `d`; `m` is the number of
  constraints of the reduced shape.
* `cor:tensor`: the bound of `thm:rcsp-sqrt` for read-twice shapes, in terms of `w(X)`, the sum
  of the widths of the variables (half the total width).
* `cor:structured`: the constraint functions are given in matrix-product form, and the program
  queries the factors `h_i`, not the functions `f_c`. A bond dimension `p` is fixed for all
  constraints; a smaller bond dimension is the case where the factors vanish outside a corner, so
  "at most `p`" is covered.
* `cor:genfun`: the paper computes over the truncated ring
  `R_{N,D} = (ℤ/2^N)[t_1,…,t_s] / (t_1^{D+1},…,t_s^{D+1})` with `D = mW` and
  `N = ⌊L⌋ + m(W + s⌈log₂(W+1)⌉) + 2`. Stated here: (1) one program of length
  `2^{c L / √log₂(2 + L/B)}` computes the partition function over every commutative ring, in
  particular over `R_{N,D}`; (2) for constraint values of degree at most `W` in each
  indeterminate with coefficients of absolute value at most `2^W`, the partition function over
  `ℤ[t_1,…,t_s]` lies in the box of polynomials of degree at most `D` in each indeterminate with
  coefficients of absolute value less than `2^{N-1}`; (3) the reduction map `ℤ[t] → R_{N,D}` is
  injective on that box; (4), which follows from (1)–(3), says it in one piece: if the program run
  over `R_{N,D}` on the reduced constraint values outputs the image of some `P` in the box, then
  `P` is the partition function. Parts (2) and (3) are facts about rings; the only complexity
  content is (1), that is `thm:rcsp-sqrt`. The program does not depend on `s` or `W`.
  NOT covered: the bit cost. An element of `R_{N,D}` is a table of `(D+1)^s` residues of `N` bits,
  that is `(L+W)^{O(s)}` bits, and a ring operation on such tables takes time polynomial in that
  size; the paper's factor `(L+W)^{O(s)}` is this, and it is not formalised here.
-/
module

public import RingCSP.Spec

@[expose] public section

namespace RingCSPSpecGroup2

open RingCSPSpec

/-! ## `cor:bounded` -/

/-- Paper `cor:bounded`: for all `r ≥ 1` and `d ≥ 2`, on reduced shapes with at most `r`
variables in each scope and domains of size at most `d`, `2^{c·m r log₂ d / √log₂(2 + m)}`
operations, with `c` absolute. -/
def CorBounded : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : Alg, ∀ (r d : ℕ), 1 ≤ r → 2 ≤ d → ∀ S : Shape, S.Reduced →
    (∀ k, (S.scope k).card ≤ r) → (∀ x, S.dom x ≤ d) →
    ComputesWithin A S
      ((2 : ℝ) ^ (c * S.m * r * Real.logb 2 d / Real.sqrt (Real.logb 2 (2 + S.m))))

/-! ## `cor:tensor` -/

/-- Every variable lies in exactly two scopes (counted as distinct constraints). -/
def ReadTwice (S : Shape) : Prop :=
  ∀ x : Fin S.n, (Finset.univ.filter (fun c : Fin S.m => x ∈ S.scope c)).card = 2

/-- `w(X)`: the sum of the widths of all variables. -/
noncomputable def varWidth (S : Shape) : ℝ := ∑ x, S.width x

/-- Paper `cor:tensor`: `2^{c·w(X)/√log₂(2 + w(X)/B)}` operations on read-twice shapes. -/
def CorTensor : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : Alg, ∀ S : Shape, S.Reduced → ReadTwice S →
    ComputesWithin A S
      ((2 : ℝ) ^ (c * varWidth S / Real.sqrt (Real.logb 2 (2 + varWidth S / S.maxWidth))))

/-! ## Straight-line programs with an oracle -/

/-- One instruction of a straight-line program that queries an oracle `Q → R`. -/
inductive OInstr (Q : Type) where
  | zero
  | one
  | neg (i : ℕ)
  | add (i j : ℕ)
  | mul (i j : ℕ)
  | query (q : Q)

/-- The results of all instructions, in order; an operand that is not the index of an earlier
result reads as 0. -/
def runO {Q : Type} (R : Type) [CommRing R] (h : Q → R) (P : List (OInstr Q)) : List R :=
  P.foldl (fun regs ins => regs ++ [match ins with
    | .zero => 0
    | .one => 1
    | .neg i => -(regs.getD i 0)
    | .add i j => regs.getD i 0 + regs.getD j 0
    | .mul i j => regs.getD i 0 * regs.getD j 0
    | .query q => h q]) []

/-! ## `cor:structured` -/

/-- A shape whose constraints are given in matrix-product form of bond dimension `p`: the scope
of constraint `c` is listed in the order `ord c = [y_1, …, y_r]`. -/
structure MPSShape where
  S : Shape
  ord : Fin S.m → List (Fin S.n)
  ord_nodup : ∀ c, (ord c).Nodup
  ord_scope : ∀ c, (ord c).toFinset = S.scope c
  p : ℕ

namespace MPSShape

variable (M : MPSShape)

/-- The arity `r` of constraint `c`. -/
abbrev arity (c : Fin M.S.m) : ℕ := (M.ord c).length

/-- The size of bond `j ∈ {0, …, r}` of constraint `c`: the outer bonds `0` and `r` have size 1
(they are absent in the paper), the others size `p`. For arity 1 both outer bonds have size 1, so
`f_c = h_1`; arity ≥ 1 follows from `ord_scope` and `Reduced`. -/
def bond (c : Fin M.S.m) (j : ℕ) : ℕ := if j = 0 ∨ j = M.arity c then 1 else M.p

/-- An oracle query: factor `h_{i+1}` of constraint `c` at left bond `a`, value `y` of its
variable `y_{i+1}`, and right bond `b`. -/
abbrev Query : Type :=
  Σ c : Fin M.S.m, Σ i : Fin (M.arity c),
    Fin (M.bond c i) × Fin (M.S.dom ((M.ord c).get i)) × Fin (M.bond c (i + 1))

/-- The constraint function of `c` given by the factors `h`:
`f_c(φ) = Σ_ℓ Π_i h_{i+1}(ℓ_i, φ(y_{i+1}), ℓ_{i+1})`, the sum over all bond values. -/
def constraintFn {R : Type} [CommRing R] (h : M.Query → R) (c : Fin M.S.m)
    (φ : M.S.FullAssign) : R :=
  ∑ ℓ : (j : Fin (M.arity c + 1)) → Fin (M.bond c j),
    ∏ i : Fin (M.arity c),
      h ⟨c, i, ℓ ⟨i, by omega⟩, φ ((M.ord c).get i), ℓ ⟨i + 1, by omega⟩⟩

/-- The partition function of the instance with these factors. -/
def partitionFn (R : Type) [CommRing R] (h : M.Query → R) : R :=
  ∑ φ : M.S.FullAssign, ∏ c : Fin M.S.m, M.constraintFn h c φ

end MPSShape

/-- An algorithm for matrix-product instances: a program for every such shape. -/
abbrev MPSAlg : Type := (M : MPSShape) → List (OInstr M.Query)

/-- Paper `cor:structured`: for all `p, d ≥ 2`, on reduced shapes with domains of size at most
`d`, `2^{c·L log₂ p / √log₂(2 + L log₂ p / log₂(d p²))}` operations, with `c` absolute. -/
def CorStructured : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : MPSAlg, ∀ (M : MPSShape) (d : ℕ), 2 ≤ M.p → 2 ≤ d → M.S.Reduced →
    (∀ x, M.S.dom x ≤ d) →
    ((A M).length : ℝ) ≤
      (2 : ℝ) ^ (c * M.S.totalWidth * Real.logb 2 M.p /
        Real.sqrt (Real.logb 2 (2 + M.S.totalWidth * Real.logb 2 M.p /
          Real.logb 2 (d * M.p ^ 2)))) ∧
    ∀ (R : Type) [CommRing R] (h : M.Query → R),
      (runO R h (A M)).getLast? = some (M.partitionFn R h)

/-! ## `cor:genfun` -/

/-- The truncated ring `(ℤ/2^N)[t_1,…,t_s] / (t_1^{D+1},…,t_s^{D+1})`. -/
abbrev TruncRing (s N D : ℕ) : Type :=
  MvPolynomial (Fin s) (ZMod (2 ^ N)) ⧸
    Ideal.span (Set.range fun i : Fin s =>
      (MvPolynomial.X i : MvPolynomial (Fin s) (ZMod (2 ^ N))) ^ (D + 1))

/-- Reduction `ℤ[t_1,…,t_s] → TruncRing s N D`. -/
noncomputable def truncMap (s N D : ℕ) : MvPolynomial (Fin s) ℤ →+* TruncRing s N D :=
  (Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom (ZMod (2 ^ N))))

/-- Polynomials of degree at most `D` in each indeterminate with every coefficient of absolute
value less than `K`. -/
def Box (s D : ℕ) (K : ℤ) : Set (MvPolynomial (Fin s) ℤ) :=
  {P | (∀ i, P.degreeOf i ≤ D) ∧ ∀ e, |P.coeff e| < K}

/-- Constraint values of degree at most `W` in each indeterminate with coefficients of absolute
value at most `2^W`. -/
def Bounded (S : Shape) (s W : ℕ) (f : Fns S (MvPolynomial (Fin s) ℤ)) : Prop :=
  ∀ c y, (∀ i, (f c y).degreeOf i ≤ W) ∧ ∀ e, |(f c y).coeff e| ≤ 2 ^ W

/-- `N = ⌊L⌋ + m(W + s⌈log₂(W+1)⌉) + 2`. -/
noncomputable def genN (S : Shape) (s W : ℕ) : ℕ :=
  ⌊S.totalWidth⌋₊ + S.m * (W + s * Nat.clog 2 (W + 1)) + 2

/-- Paper `cor:genfun`, in the straight-line-program model (see the header for what is not
covered): one program of length `2^{c L/√log₂(2 + L/B)}` per reduced shape; for every `s, W ≥ 1`
and bounded constraint values over `ℤ[t_1,…,t_s]`, the partition function lies in the box with
`D = mW` and bound `2^{N-1}`, and the reduction to `TruncRing s N D` is injective on that box. -/
def CorGenfun : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : Alg, ∀ S : Shape, S.Reduced →
    ComputesWithin A S
      ((2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)))) ∧
    ∀ s W : ℕ, 1 ≤ s → 1 ≤ W →
      (∀ f : Fns S (MvPolynomial (Fin s) ℤ), Bounded S s W f →
        RingCSPSpec.partitionFn S _ f ∈ Box s (S.m * W) (2 ^ (genN S s W - 1))) ∧
      Set.InjOn (truncMap s (genN S s W) (S.m * W)) (Box s (S.m * W) (2 ^ (genN S s W - 1))) ∧
      (∀ f : Fns S (MvPolynomial (Fin s) ℤ), Bounded S s W f →
        ∀ P ∈ Box s (S.m * W) (2 ^ (genN S s W - 1)),
          (runSLP S (TruncRing s (genN S s W) (S.m * W))
              (fun c y => truncMap s (genN S s W) (S.m * W) (f c y)) (A S)).getLast?
            = some (truncMap s (genN S s W) (S.m * W) P) →
          P = RingCSPSpec.partitionFn S _ f)

end RingCSPSpecGroup2
