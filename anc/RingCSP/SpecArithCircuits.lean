/-
Ring CSP paper, Lean specification: `cor:arith-circuits` (arithmetic circuits for the partition
polynomial), statements only, no proofs.

## The statement in words

Let `I` be a reduced instance of Ring CSP with total width `L` and largest constraint width `B`,
whose values `f_c(y)` (`c` a constraint, `y` an assignment of its scope) are distinct
indeterminates over `ℤ`. Then a division-free arithmetic circuit over `ℤ` on these indeterminates
of size `2^{O(L/√log₂(2+L/B))}` computes the polynomial `Z(I) = Σ_φ Π_c f_c(φ|_{S_c})`, and one
algorithm writes this circuit, given the shape of `I`, in time `2^{O(L/√log₂(2+L/B))}`.

The instance with indeterminate values is determined by its shape (`RingCSPSpec.Shape`: variables,
domain sizes, scopes), so the circuit is a function of the shape. The indeterminates are indexed
by `Var S = Σ c, Assign (scope c)`, and `Z(I)` is `partitionPoly S ∈ ℤ[Var S]`.

* `CorArithCircuitsSize`: for some `c > 0`, every reduced shape `S` has a well-formed circuit with
  at most `2^{c L/√log₂(2+L/B)}` gates whose output, evaluated in `MvPolynomial (Var S) ℤ` at the
  indeterminates, is `partitionPoly S`.
* `CorArithCircuits` (the full statement): moreover the circuits are written by ONE single-tape
  Turing machine of Cslib, from the description `encNats (shapeNats S)` of the shape (as in
  `RingCSPSpecUniform`), within `(⌈T⌉ · (descLen S + 1))^e` steps, `T` the size bound.

`CorArithCircuits` implies `CorArithCircuitsSize` (the Lean proof of the latter is a projection).

## The circuit model

A circuit for the shape `S` is a list of gates; gate `k` is

* `input c y`: the indeterminate `X_{(c,y)}`;
* `zero`, `one`: the constants `0` and `1`;
* `neg i`: `−(gate i)`; `add i j`, `mul i j`: `gate i + gate j`, `gate i · gate j`;

with `i, j < k` (`WellFormed`: every operand is an earlier gate, so the circuit is acyclic). The
output is the last gate. The size is the number of gates, inputs and constants included. There is
no division gate. Evaluation (`values`, `output`) is over any commutative ring `R` at any point
`v : Var S → R`; the statement uses `R = ℤ[Var S]` and `v = X`, i.e. the polynomial computed.
The description of a circuit (`circNats`) uses the tags of `RingCSPSpecUniform.instrNats`: `0` zero,
`1` one, `2 i` neg, `3 i j` add, `4 i j` mul, `5 c y…` input (the values of `y` on the scope of
`c` in increasing variable order); it is decodable given the shape.

## Deviations (justified)

1. Constants and negation. The paper's circuit has addition and multiplication gates whose
   operands are `0`, `1`, `−1`, indeterminates or earlier gates. Here the constants are gates
   `zero`, `one` only, and `−1` is replaced by a unary gate `neg` (`neg i` is `(−1)·(gate i)`).
   This is the standard division-free circuit over `ℤ` with `+`, `−`, `×`, restricted to the
   constants `0, 1`: every integer constant is a subcircuit, so no information is hidden in large
   constants. A circuit of the paper's form with `s` gates and `−1` operands becomes one of this
   form with at most `3s + 3` gates (`s` operation gates, at most `2s` input gates, and the gates
   `zero`, `one`, `neg one`), and conversely (`neg i` becomes `mul` with a `−1` operand), so the
   bound `2^{O(·)}` is the same.
2. Size. All gates are counted, including inputs and constants (the paper counts the ring
   operations plus one final gate). This makes the existence statement stronger, and is equivalent
   up to a constant factor; it is attainable since there are at most `L · 2^B` indeterminates.
3. The paper's last gate "the sum of the output of `𝒜` and `0`" (so that the output is a gate even
   when `𝒜` returns an input or a constant) is not needed: inputs and constants are gates here.
4. "An algorithm writes this circuit … in time `2^{O(·)}`" is stated, as in `RingCSPSpecUniform`, for
   one single-tape Turing machine of Cslib reading the binary description of the shape, within
   `(⌈T⌉ · (descLen S + 1))^e` steps with `T = 2^{c L/√log₂(2+L/B)}`. For reduced shapes
   `descLen S` is polynomial in `L` and `log L = O(L/√log₂(2+L/B))`, so this is `2^{O(·)}`; the
   bound is closed under squaring (double `c`), so the exponent `e` carries no extra content.
   The output word is the description of the whole circuit, so the machine's time also bounds the
   bit length of the circuit.
5. As in `RingCSPSpec` Part A, the statement is for reduced shapes (`Shape.Reduced`); the reduction of
   `sec:model` is not part of it, and indeterminates of removed constraints do not occur.
6. `T = 2^{c L/√log₂(2+L/B)}` is exactly the bound of `RingCSPSpec.ThmRcspSqrt` (`L = totalWidth`,
   `B = maxWidth`, real widths, never rounded). One `c` serves the size and the time bound
   (harmless, `arithBound` is monotone in `c`).

Notes. `WellFormed` (every operand before its gate) is not part of `RingCSPSpec.ThmRcspSqrt`, whose
programs read out-of-range operands as `0`; the proof shows that the programs written by the
uniform machine are well formed. `polyOf C = some (partitionPoly S)` is equivalent to correctness
over every commutative ring and every choice of values, by evaluation, which is the paper's
sentence after `cor:arith-circuits`.
-/
module

public import RingCSP.SpecUniform

@[expose] public section

namespace RingCSPSpecArithCircuits

open RingCSPSpec RingCSPSpecUniform

/-! ## Indeterminates and the partition polynomial -/

/-- The indeterminates of a shape: one for every constraint `c` and every assignment `y` of its
scope (the value `f_c(y)`). -/
abbrev Var (S : Shape) : Type := (c : Fin S.m) × S.Assign (S.scope c)

/-- The partition polynomial `Z(I) = Σ_φ Π_c X_{(c, φ|_{S_c})}` of the instance of shape `S` whose
constraint values are the indeterminates. -/
noncomputable def partitionPoly (S : Shape) : MvPolynomial (Var S) ℤ :=
  ∑ φ : S.FullAssign, ∏ c : Fin S.m, MvPolynomial.X ⟨c, fun x => φ x⟩

/-! ## Circuits -/

/-- A gate; operands are indices of earlier gates. -/
inductive Gate (S : Shape) where
  /-- The indeterminate `X_{(c,y)}`. -/
  | input (c : Fin S.m) (y : S.Assign (S.scope c))
  /-- The constant `0`. -/
  | zero
  /-- The constant `1`. -/
  | one
  /-- `−(gate i)`. -/
  | neg (i : ℕ)
  /-- `gate i + gate j`. -/
  | add (i j : ℕ)
  /-- `gate i · gate j`. -/
  | mul (i j : ℕ)

/-- A division-free arithmetic circuit over `ℤ` on the indeterminates of `S`: its gates in order.
The output is the last gate; the size is the length. -/
abbrev Circuit (S : Shape) : Type := List (Gate S)

/-- All operands of the gate are below `k`. -/
def Gate.ArgsBelow {S : Shape} (k : ℕ) : Gate S → Prop
  | .input _ _ => True
  | .zero => True
  | .one => True
  | .neg i => i < k
  | .add i j => i < k ∧ j < k
  | .mul i j => i < k ∧ j < k

/-- Every operand of gate `k` is an earlier gate (the circuit is acyclic). -/
def WellFormed {S : Shape} (C : Circuit S) : Prop :=
  ∀ (k : ℕ) (hk : k < C.length), C[k].ArgsBelow k

/-- The values of all gates, in order, over a commutative ring `R` at the point `v`. (In a
well-formed circuit every operand is an earlier gate; the default `0` is never read.) -/
def values {S : Shape} (R : Type) [CommRing R] (v : Var S → R) (C : Circuit S) : List R :=
  C.foldl (fun vals g => vals ++ [match g with
    | .input c y => v ⟨c, y⟩
    | .zero => 0
    | .one => 1
    | .neg i => -(vals.getD i 0)
    | .add i j => vals.getD i 0 + vals.getD j 0
    | .mul i j => vals.getD i 0 * vals.getD j 0]) []

/-- The output: the value of the last gate (`none` for the empty circuit). -/
def output {S : Shape} (R : Type) [CommRing R] (v : Var S → R) (C : Circuit S) : Option R :=
  (values R v C).getLast?

/-- The polynomial computed by the circuit (evaluation at the indeterminates). -/
noncomputable def polyOf {S : Shape} (C : Circuit S) : Option (MvPolynomial (Var S) ℤ) :=
  output (MvPolynomial (Var S) ℤ) MvPolynomial.X C

/-! ## Descriptions of circuits -/

/-- A gate as a list of numbers (the tags of `RingCSPSpecUniform.instrNats`). -/
def gateNats (S : Shape) : Gate S → List ℕ
  | .zero => [0]
  | .one => [1]
  | .neg i => [2, i]
  | .add i j => [3, i, j]
  | .mul i j => [4, i, j]
  | .input c y => 5 :: c.val :: (scopeList S c).attach.map
      (fun x => (y ⟨x.1, by simpa [scopeList] using x.2⟩).val)

/-- A circuit as a list of numbers. -/
def circNats (S : Shape) (C : Circuit S) : List ℕ := C.flatMap (gateNats S)

/-! ## Statements -/

/-- The size bound `2^{c L / √log₂(2 + L/B)}` of `thm:rcsp-sqrt`. -/
noncomputable def arithBound (c : ℝ) (S : Shape) : ℝ :=
  (2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)))

/-- Paper `cor:arith-circuits`, size part: every reduced shape has a well-formed circuit with at
most `2^{c L/√log₂(2+L/B)}` gates computing the partition polynomial. -/
def CorArithCircuitsSize : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ S : Shape, S.Reduced →
    ∃ C : Circuit S, WellFormed C ∧ (C.length : ℝ) ≤ arithBound c S ∧
      polyOf C = some (partitionPoly S)

/-- Paper `cor:arith-circuits`: the circuits of the size part, written from the description of
the shape by one single-tape Turing machine within `(⌈T⌉ · (descLen S + 1))^e` steps. -/
def CorArithCircuits : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (e : ℕ) (K : (S : Shape) → Circuit S),
      Function.Injective enc ∧
      ∀ S : Shape, S.Reduced →
        WellFormed (K S) ∧ ((K S).length : ℝ) ≤ arithBound c S ∧
        polyOf (K S) = some (partitionPoly S) ∧
        M.OutputsWithinTime ((encNats (shapeNats S)).map enc)
          ((encNats (circNats S (K S))).map enc) ((⌈arithBound c S⌉₊ * (descLen S + 1)) ^ e)

end RingCSPSpecArithCircuits
