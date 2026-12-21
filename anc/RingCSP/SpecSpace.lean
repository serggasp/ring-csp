/-
Ring CSP paper, Lean specification: polynomial space for the Ring CSP algorithms (statements only,
no proofs).

Paper `rem:space` = `prop:space`. "All algorithms in this paper use polynomial space. The
algorithm of `lem:general` with `K = K_j`, `e = e_j` and the algorithm of `lem:iterate` as `B`
uses space `poly(L + K_j)`, where a ring element counts as one unit and the input and the
evaluations of its constraint functions are not counted. So the algorithm of `prop:rcsp-rate`
(`rem:rcsp-rate` in the paper, `prop:rcsp-rate` in the paper) uses space `poly(L)`, and so does that of `thm:rcsp` for fixed `ε`." The proof: no table is
stored; every time bound adds and multiplies the times of nested computations, each repeated
whenever its value is needed, nested to depth `O(j)`. For `thm:rcsp-sqrt` a variant of the
algorithm (crossing tests split into segments of `λ_{0,i}` bits) keeps the computation of the
values of `lem:pieces` in polynomial space.

Model: register programs (`RInstr`, `rrun`). Part A's straight-line programs (`RingCSPSpec.Instr`)
append every result to a growing list, so a program of length `T` stores `T` ring elements. A
register program instead writes each result into a register `d` (overwriting it) and reads
registers; all registers start at `0`; its space is the number of registers it names: every
register index it writes or reads is `< Sp`. The output is register `0` at the end. A constraint
evaluation (`query d q`) writes the answer of query `q` into register `d`; the input (the
constraint functions) is not stored in registers, as in the paper. As in Part A, the program may
depend on the shape in any way (non-uniform); its length is the number of ring operations and
constraint evaluations, and it must compute the partition function over every commutative ring
(universe 0) and every choice of constraint functions.

`RProgWithin P v T Sp` (generic over the query type `Q`, for later specs whose programs query
other oracles) and `RComputesWithin A S T Sp` (programs of `RAlg`, queries of a shape) are the
reusable definitions: at most `T` instructions, every register index `< Sp`, and the result
register `0` equals the value.

Statements (the time bounds are exactly those of `RingCSPSpec`, the space is `a · (L + 1)^d`):
* `SpaceRcsp`: for every `ε > 0` there are `C ≥ 1`, `a`, `d` and an algorithm with at most
  `C^B · 2^{εL}` instructions and `a (L+1)^d` registers (`a`, `d` may depend on `ε`, "for fixed
  `ε`").
* `SpaceRcspRate`: `2^{cL/(log₂(2+L/B))^{1/61}}` instructions, `a (L+1)^d` registers.
* `SpaceRcspSqrt`: `2^{cL/√log₂(2+L/B)}` instructions, `a (L+1)^d` registers.

Deviations from the paper.
1. Space counts ring elements only. The bookkeeping of the paper's algorithms (current
   assignments, maps `σ`, `π`, `ι`, loop counters: `O(K²λ + K_j^7)` bits, `poly(L + K_j)`) is the
   control of a non-uniform program and is not charged; it corresponds to the position in the
   program, `log₂ T = O(L)` bits. A uniform version (a machine of polynomial work space that
   produces the instructions while they are executed) is not stated here.
2. Integer constants (the values of `lem:pieces`) are part of the program text and are built from
   `1` by instructions (Horner's rule, two registers); these instructions are counted in the
   length bound, and only the bit strings themselves are program text. So the
   variant of the `thm:rcsp-sqrt` algorithm with segments, which the paper needs only to compute
   the values of `lem:pieces` in polynomial space, is not needed: the statements hold for the
   unmodified algorithm.
3. The three statements are about algorithms with the operation bounds of `thm:rcsp`,
   `prop:rcsp-rate`, `thm:rcsp-sqrt`, not about one specific algorithm. The proof
   (`RingCSP/Space/`) uses one algorithm, the ring tree of the uniform
   layer (`RingCSP.Unif.uTree`, the algorithm of `thm:rcsp-sqrt`) evaluated depth first, for all
   three; its bound implies the other two, as for `RingCSPSpecUniform`. The level statement of
   `prop:space` (`lem:general` with `K = K_j`, `e = e_j`, space `poly(L + K_j)`) is not stated
   separately; the proof gives `O(j)` registers, `j = O(log L)`.

Strength. In this model a polynomial register bound is close to automatic for any tree-shaped
computation (evaluating the larger child first needs about `log₂(size) + 2` registers). So the
content of these statements is essentially a formula-size bound: the time bounds of `RingCSPSpec` hold
with every recomputation counted, that is, without storing any table. This is the paper's first
proof sentence and strengthens the DAG-style statements of `RingCSPSpec`, but the paper's work-space
claim (the `poly(L + K_j)` bookkeeping bits, depth `O(j)`, the segment variant for `lem:pieces`)
lives only in a uniform version, listed below. The proof gives `28 (L + 1)` registers,
independent of `ε`.

Not yet stated (faithful form of the work-space claim): a uniform machine of polynomial work
space that produces the instructions while they are executed, with the segment variant of
`lem:pieces`.

Not yet stated with a space bound ("all algorithms in this paper use polynomial space"):
`cor:main`, `cor:rates`(a), `cor:rates`(b), ETH (`RingCSPSpec`, `RingCSPSpecRatesA`; single-tape machines);
`cor:boolean`, `cor:weighted`, `cor:wide` (`RingCSPSpecGroup3`); `cor:value` (`RingCSPSpecValue`);
`cor:bounded`, `cor:tensor`, `cor:structured`, `cor:genfun` (`RingCSPSpecGroup2`, `RingCSPSpecProg`);
the uniform versions (`RingCSPSpecUniform`); and the later corollaries (large constraints, weighted
rates, chromatic number, set cover, ...), whose specs may use `RProgWithin`/`RComputesWithin`.
-/
module

public import RingCSP.Spec

@[expose] public section

namespace RingCSPSpecSpace

open RingCSPSpec

/-! ## Register programs over an arbitrary query type -/

/-- One instruction of a register program: the result is written into register `d`; the
operands `i`, `j` are registers. `query d q` writes the answer of the query `q`. -/
inductive RInstr (Q : Type) where
  | zero (d : ℕ)
  | one (d : ℕ)
  | neg (d i : ℕ)
  | add (d i j : ℕ)
  | mul (d i j : ℕ)
  | query (d : ℕ) (q : Q)

namespace RInstr

variable {Q : Type}

/-- The registers named by an instruction (written or read). -/
def regs : RInstr Q → List ℕ
  | .zero d => [d]
  | .one d => [d]
  | .neg d i => [d, i]
  | .add d i j => [d, i, j]
  | .mul d i j => [d, i, j]
  | .query d _ => [d]

end RInstr

/-- One step: the new contents of the registers. -/
def rstep {Q R : Type} [CommRing R] (env : Q → R) (regs : ℕ → R) : RInstr Q → ℕ → R
  | .zero d => Function.update regs d 0
  | .one d => Function.update regs d 1
  | .neg d i => Function.update regs d (-regs i)
  | .add d i j => Function.update regs d (regs i + regs j)
  | .mul d i j => Function.update regs d (regs i * regs j)
  | .query d q => Function.update regs d (env q)

/-- The registers after running `P`, all registers `0` at the start; queries answered by `env`. -/
def rrun {Q R : Type} [CommRing R] (env : Q → R) (P : List (RInstr Q)) : ℕ → R :=
  P.foldl (rstep env) (fun _ => 0)

/-- `P` has at most `T` instructions, names only registers `< Sp`, and ends with the value `v`
in register `0`, over every commutative ring and all query answers. -/
def RProgWithin {Q : Type} (P : List (RInstr Q)) (v : (R : Type) → [CommRing R] → (Q → R) → R)
    (T Sp : ℝ) : Prop :=
  (P.length : ℝ) ≤ T ∧ (∀ ins ∈ P, ∀ i ∈ ins.regs, (i : ℝ) < Sp) ∧
    ∀ (R : Type) [CommRing R] (env : Q → R), rrun env P 0 = v R env

/-! ## Register programs for Ring CSPs -/

/-- The queries of a shape: a constraint and an assignment to its scope. -/
abbrev SQuery (S : Shape) : Type := (c : Fin S.m) × S.Assign (S.scope c)

/-- An algorithm: a register program for every shape. -/
abbrev RAlg : Type := (S : Shape) → List (RInstr (SQuery S))

/-- The program of `A` for `S` has at most `T` instructions and at most `Sp` registers, and
computes the partition function in register `0`, over every commutative ring and every choice
of constraint functions. -/
def RComputesWithin (A : RAlg) (S : Shape) (T Sp : ℝ) : Prop :=
  RProgWithin (A S) (fun R _ env => partitionFn S R (fun c y => env ⟨c, y⟩)) T Sp

/-- Paper `rem:space`/`prop:space` for `thm:rcsp`: for every `ε > 0`, an algorithm with
`C_ε^B · 2^{εL}` operations and space polynomial in `L` (for fixed `ε`). -/
def SpaceRcsp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∃ (a d : ℕ) (A : RAlg), ∀ S : Shape, S.Reduced →
    RComputesWithin A S (C ^ S.maxWidth * (2 : ℝ) ^ (ε * S.totalWidth))
      ((a : ℝ) * (S.totalWidth + 1) ^ d)

/-- Paper `rem:space`/`prop:space` for `prop:rcsp-rate`: space polynomial in `L`. -/
def SpaceRcspRate : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ (a d : ℕ) (A : RAlg), ∀ S : Shape, S.Reduced →
    RComputesWithin A S
      ((2 : ℝ) ^ (c * S.totalWidth /
        (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) ^ ((1 : ℝ) / 61)))
      ((a : ℝ) * (S.totalWidth + 1) ^ d)

/-- Paper `rem:space`/`prop:space` for `thm:rcsp-sqrt` (in the paper: "a variant of the
algorithm of `thm:rcsp-sqrt` also uses polynomial space"). -/
def SpaceRcspSqrt : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ (a d : ℕ) (A : RAlg), ∀ S : Shape, S.Reduced →
    RComputesWithin A S
      ((2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))))
      ((a : ℝ) * (S.totalWidth + 1) ^ d)

end RingCSPSpecSpace
