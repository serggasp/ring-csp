/-
Ring CSP paper, Lean specification (statements only, no proofs).

Paper: the paper ("Ring CSP" paper). This file states, in
Lean 4 over Mathlib, Cslib and Algolean, the results to be formalised. It contains definitions and
`Prop`-valued statements only. The development proves every `Prop` defined below in namespace
`RingCSPSpec`, and `#print axioms` of each proof shows only `propext`, `Classical.choice` and
`Quot.sound`.

Two models are used.

* Part A, straight-line programs over rings (paper: `thm:rcsp`, `prop:rcsp-rate`,
  `thm:rcsp-sqrt`). For each shape of instance the algorithm gives a straight-line program whose
  instructions are 0, 1, negation, addition, multiplication and the evaluation of a constraint
  function at a fixed assignment. The program must output the partition function over every
  commutative ring and every choice of constraint functions; its length is the cost. A
  straight-line program cannot branch on ring values, so the ring is accessed only through these
  operations. The program may depend on the shape in any way: Part A is a statement about the
  size of arithmetic circuits (algebraic complexity), not about running time. Uniformity and
  running time are the subject of Part B. Rings are restricted to universe 0.
  The paper first removes variables with fewer than two values, variables in no scope and
  constraints with empty scope; Part A is stated for shapes where that reduction is done
  (`Shape.Reduced`).
* Part B, single-tape Turing machines of Cslib (paper: `cor:main`, the single algorithm at the start of `sec:weighted-rate`, and the failure
  of ETH). The machine is a genuine `Cslib.Turing.SingleTapeTM` and every step counts. The machine
  is fixed before the formula. Formulas use Algolean's encoding, in which variable names are
  binary words and clauses may repeat, so the time bound has a factor polynomial in the input
  length, as in the usual statement of ETH. The development may build the machine with
  Algolean's `Prog (TMQuery tm)` and its compiler (`Compiler.compile`, `Compiler.time_bound`).

Not stated here: `prop:space` (polynomial space), `rem:necessary`, `cor:rates`, and the
corollaries of the section on further consequences.
-/
module

public import Mathlib
public import Algolean.Models.SingleTapeTM.Solves
public import Algolean.Problems.SAT.Basic
public import Algolean.Problems.SingleTapeTM.Encodings.SAT

@[expose] public section

namespace RingCSPSpec

/-! ## Part A: Ring CSPs and straight-line programs -/

/-- The shape of a Ring CSP instance: everything except the constraint functions.
`n` variables with domain sizes `dom x ≥ 1`, and `m` constraints with scopes `scope c`. -/
structure Shape where
  n : ℕ
  m : ℕ
  dom : Fin n → ℕ
  dom_pos : ∀ x, 0 < dom x
  scope : Fin m → Finset (Fin n)

namespace Shape

variable (S : Shape)

/-- Assignments to a set `U` of variables. -/
abbrev Assign (U : Finset (Fin S.n)) : Type := (x : U) → Fin (S.dom x)

/-- Full assignments. -/
abbrev FullAssign : Type := (x : Fin S.n) → Fin (S.dom x)

/-- The width `log₂ |D_x|` of a variable (a real number, never rounded). -/
noncomputable def width (x : Fin S.n) : ℝ := Real.logb 2 (S.dom x)

/-- The width of a constraint: the sum of the widths of its scope. -/
noncomputable def cwidth (c : Fin S.m) : ℝ := ∑ x ∈ S.scope c, S.width x

/-- Total width `L`: the sum of the constraint widths. -/
noncomputable def totalWidth : ℝ := ∑ c, S.cwidth c

/-- Largest constraint width `B` (0 if there is no constraint). -/
noncomputable def maxWidth : ℝ := ⨆ c, S.cwidth c

/-- The paper's standing assumption after its linear-time reduction: at least one constraint,
nonempty scopes, at least two values per variable, and every variable in some scope. -/
def Reduced : Prop :=
  0 < S.m ∧ (∀ c, (S.scope c).Nonempty) ∧ (∀ x, 2 ≤ S.dom x) ∧ ∀ x, ∃ c, x ∈ S.scope c

end Shape

/-- Constraint functions with values in `R`. -/
abbrev Fns (S : Shape) (R : Type) : Type := (c : Fin S.m) → S.Assign (S.scope c) → R

/-- The partition function `Z = Σ_φ Π_c f_c(φ|_{S_c})`. -/
def partitionFn (S : Shape) (R : Type) [CommRing R] (f : Fns S R) : R :=
  ∑ φ : S.FullAssign, ∏ c : Fin S.m, f c (fun x => φ x)

/-- One instruction of a straight-line program; operands are indices of earlier results. -/
inductive Instr (S : Shape) where
  | zero
  | one
  | neg (i : ℕ)
  | add (i j : ℕ)
  | mul (i j : ℕ)
  | eval (c : Fin S.m) (y : S.Assign (S.scope c))

/-- The results of all instructions, in order. An operand that is not the index of an earlier
result reads as 0. -/
def runSLP (S : Shape) (R : Type) [CommRing R] (f : Fns S R) (P : List (Instr S)) : List R :=
  P.foldl (fun regs ins => regs ++ [match ins with
    | .zero => 0
    | .one => 1
    | .neg i => -(regs.getD i 0)
    | .add i j => regs.getD i 0 + regs.getD j 0
    | .mul i j => regs.getD i 0 * regs.getD j 0
    | .eval c y => f c y]) []

/-- An algorithm: a straight-line program for every shape. -/
abbrev Alg : Type := (S : Shape) → List (Instr S)

/-- The program of `A` for `S` has at most `T` instructions and its last result is the partition
function, over every commutative ring and every choice of constraint functions. -/
def ComputesWithin (A : Alg) (S : Shape) (T : ℝ) : Prop :=
  ((A S).length : ℝ) ≤ T ∧
  ∀ (R : Type) [CommRing R] (f : Fns S R),
    (runSLP S R f (A S)).getLast? = some (partitionFn S R f)

/-- Paper `thm:rcsp`: for every `ε > 0` there are `C_ε ≥ 1` and an algorithm with
`C_ε^B · 2^{εL}` operations. -/
def ThmRcsp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∃ A : Alg, ∀ S : Shape, S.Reduced →
    ComputesWithin A S (C ^ S.maxWidth * (2 : ℝ) ^ (ε * S.totalWidth))

/-- Paper `prop:rcsp-rate`: `2^{c L / (log₂(2 + L/B))^{1/61}}` operations. -/
def ThmRcspRate : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : Alg, ∀ S : Shape, S.Reduced →
    ComputesWithin A S
      ((2 : ℝ) ^ (c * S.totalWidth /
        (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) ^ ((1 : ℝ) / 61)))

/-- Paper `thm:rcsp-sqrt`: `2^{c L / sqrt(log₂(2 + L/B))}` operations. -/
def ThmRcspSqrt : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : Alg, ∀ S : Shape, S.Reduced →
    ComputesWithin A S
      ((2 : ℝ) ^ (c * S.totalWidth /
        Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))))

/-! ## Part B: #k-SAT and ETH on single-tape Turing machines -/

open Algolean.Problems.SAT

/-- Formulas use Algolean's variable names (`List Bool`) and its tape encoding. -/
abbrev Formula : Type := CNF Variable

/-- The variables that occur in a formula. -/
def vars (F : Formula) : Finset Variable :=
  (F.flatMap (fun cl => cl.map Literal.name)).toFinset

/-- Every clause has at most `k` literals. -/
def IsKCNF (k : ℕ) (F : Formula) : Prop := ∀ cl ∈ F, cl.length ≤ k

/-- The number of satisfying assignments of the variables that occur in `F`. -/
noncomputable def countSat (F : Formula) : ℕ :=
  Fintype.card {φ : vars F → Bool //
    F.eval (fun v => if h : v ∈ vars F then φ ⟨v, h⟩ else false) = true}

/-- The binary output word (least significant bit first; empty for 0) of a natural number. -/
def natWord (N : ℕ) : List Bool := Nat.bits N

/-- The time bound `c · ⌈2^{δ n}⌉ · (|input| + 1)^d`, with `n` the number of variables. -/
noncomputable def timeBound (Γ : Type) [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    (δ : ℝ) (c d : ℕ) (F : Formula) : ℕ :=
  c * ⌈(2 : ℝ) ^ (δ * (vars F).card)⌉₊ * (((encodingOver (Γ := Γ)).encode F).length + 1) ^ d

/-- The machine `M`, on the encoding of every `k`-CNF formula `F`, halts with the binary count of
satisfying assignments, written in `Γ` via `out`, as its output, within `T F` steps. -/
def CountsWithin {Γ : Type} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    (M : Cslib.Turing.SingleTapeTM Γ) (k : ℕ) (out : Bool → Γ) (T : Formula → ℕ) : Prop :=
  ∀ F : Formula, IsKCNF k F →
    M.OutputsWithinTime ((encodingOver (Γ := Γ)).encode F) ((natWord (countSat F)).map out) (T F)

/-- Paper `cor:main`: for every integer `k ≥ 2` and `δ > 0`, #k-SAT on `n` variables in time
`O(2^{δ n})` times a polynomial in the input length, on a single-tape Turing machine. -/
def CorMainCount : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (out : Bool → Γ) (c d : ℕ),
      Function.Injective out ∧ CountsWithin M k out (timeBound Γ δ c d)

/-- Paper, the single algorithm in the number of variables at the start of `sec:weighted-rate`: for every `k ≥ 2`, one machine counts in time `2^{o(n)}` times a fixed
polynomial in the input length. -/
def CorRatesUniform : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (out : Bool → Γ) (d : ℕ),
      Function.Injective out ∧
      ∀ δ : ℝ, 0 < δ → ∃ c : ℕ, CountsWithin M k out (timeBound Γ δ c d)

/-- ETH is false: for every `δ > 0`, a fixed single-tape machine decides 3-SAT within
`c · 2^{δ n} · (|input| + 1)^d` steps on every 3-CNF formula with `n` variables. -/
def EthFalse : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (yes : List Γ) (c d : ℕ),
      ∀ F : Formula, IsKCNF 3 F →
        ∃ output : List Γ,
          M.OutputsWithinTime ((encodingOver (Γ := Γ)).encode F) output (timeBound Γ δ c d F) ∧
          (output = yes ↔ F ∈ CNF.satisfiable)

end RingCSPSpec
