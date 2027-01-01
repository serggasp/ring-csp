/-
Ring CSP paper, Lean specification: uniform versions of the Ring CSP results (statements only, no
proofs).

Uniformity. In Part A (and `RingCSPSpecProg.lean`) the program may depend on the shape in any way. Here
ONE single-tape Turing machine of Cslib (as in Part B) reads a binary description of the shape and
writes the straight-line program; its running time is charged. The algorithm is then: run the
machine, then run the program with the ring operations and constraint evaluations as oracle
queries (each query costs 1, as in `RingCSPSpecProg.lean`; a straight-line program is a `Prog` of
`RingQ` queries with as many queries as instructions). So the bookkeeping is charged by the machine
steps, and the ring work by the program length. The machine has `(⌈T⌉ · (descLen + 1))^d` steps,
where `T` is the bound of the paper and `descLen` the length of the description (at most
`O(L log L)` and at least about `√L`, as `L ≤ descLen²`, for reduced shapes, so `poly(descLen)` and
`poly(L)` agree). Every bound below is closed under squaring (halve `ε`
or double `c`), so this has the same content as `⌈T⌉ · poly(L)` steps. This is a new claim: the
paper charges the bookkeeping of `thm:rcsp-sqrt` only by the remark on space, and proves a machine
only for `cor:main` and the single algorithm at the start of `sec:weighted-rate`. Unlike `prop:space`, the written program stores all its `T`
results, so space is not bounded here.

Encodings: a natural number `k` is written as `true, b` for every bit `b` of `k` (least significant
first) followed by `false`; a list of numbers as the concatenation. A shape is the list
`n, m, dom 0, …, dom (n−1)`, then for every constraint the size of its scope and its variables in
increasing order. An instruction is a tag (`0` zero, `1` one, `2` neg, `3` add, `4` mul, `5` eval)
followed by its operands; `eval c y` is followed by `c` and the values of `y` on the variables of
the scope in increasing order. A program is decodable given its shape (the number of values after
`eval c` is the size of the scope of `c`). The machine writes symbols of an alphabet `Γ` through an injective
map `Bool → Γ`.

Statements: `thm:rcsp` (one machine for each `ε`), `prop:rcsp-rate`, `thm:rcsp-sqrt`,
`cor:bounded`, `cor:tensor`, `cor:structured` (the machine reads the shape, the orders of the
scopes and `p`, and writes a program of factor queries). `cor:genfun` and `cor:value` use the
program of `thm:rcsp-sqrt`; its bit costs are stated non-uniformly in `RingCSPSpecProg.lean`.
`cor:value` is not stated here.
-/
module

public import RingCSP.SpecProg

@[expose] public section

namespace RingCSPSpecUniform

open RingCSPSpec RingCSPSpecGroup2

/-! ## Encodings -/

/-- A number: `true, b` for every bit `b` (least significant first), then `false`. -/
def encNat (k : ℕ) : List Bool := (Nat.bits k).flatMap (fun b => [true, b]) ++ [false]

/-- A list of numbers. -/
def encNats (l : List ℕ) : List Bool := l.flatMap encNat

/-- The variables of a scope in increasing order. -/
def scopeList (S : Shape) (c : Fin S.m) : List (Fin S.n) := (S.scope c).sort (· ≤ ·)

/-- The description of a shape as a list of numbers. -/
def shapeNats (S : Shape) : List ℕ :=
  [S.n, S.m] ++ List.ofFn (fun x => S.dom x) ++
    (List.ofFn fun c => (scopeList S c).length :: (scopeList S c).map Fin.val).flatten

/-- An instruction as a list of numbers. -/
def instrNats (S : Shape) : Instr S → List ℕ
  | .zero => [0]
  | .one => [1]
  | .neg i => [2, i]
  | .add i j => [3, i, j]
  | .mul i j => [4, i, j]
  | .eval c y => 5 :: c.val :: (scopeList S c).attach.map
      (fun x => (y ⟨x.1, by simpa [scopeList] using x.2⟩).val)

/-- A program as a list of numbers. -/
def progNats (S : Shape) (P : List (Instr S)) : List ℕ := P.flatMap (instrNats S)

/-- The machine `M`, on the description of `S`, writes the program `P` within `t` steps. -/
def Writes {Γ : Type} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (S : Shape) (P : List (Instr S))
    (t : ℕ) : Prop :=
  M.OutputsWithinTime ((encNats (shapeNats S)).map enc) ((encNats (progNats S P)).map enc) t

/-- The length of the description of `S`. -/
def descLen (S : Shape) : ℕ := (encNats (shapeNats S)).length

/-- One machine writes, for every index `i` and every reduced shape `S` in the class `K i`, a
program with at most `T i S` instructions that computes the partition function over every
commutative ring, within `(⌈T i S⌉ · (descLen S + 1))^e` steps. The machine and the programs do not
depend on `i`. -/
def UniformWithinE {ι : Type} (e : ℕ) (K : ι → Shape → Prop) (T : ι → Shape → ℝ) : Prop :=
  ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
    (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (A : Alg),
    Function.Injective enc ∧
    ∀ (i : ι) (S : Shape), S.Reduced → K i S →
      ComputesWithin A S (T i S) ∧ Writes M enc S (A S) ((⌈T i S⌉₊ * (descLen S + 1)) ^ e)

/-- `UniformWithinE` for some exponent `e`. -/
def UniformWithin {ι : Type} (K : ι → Shape → Prop) (T : ι → Shape → ℝ) : Prop :=
  ∃ e : ℕ, UniformWithinE e K T

/-- Uniform `thm:rcsp`: one exponent `e` for all `ε > 0`; for every `ε`, a machine and a
constant `C_ε`. -/
def ThmRcspU : Prop :=
  ∃ e : ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧
    UniformWithinE e (ι := Unit) (fun _ _ => True)
      (fun _ S => C ^ S.maxWidth * (2 : ℝ) ^ (ε * S.totalWidth))

/-- Uniform `prop:rcsp-rate`. -/
def ThmRcspRateU : Prop :=
  ∃ c : ℝ, 0 < c ∧ UniformWithin (ι := Unit) (fun _ _ => True) (fun _ S =>
    (2 : ℝ) ^ (c * S.totalWidth / (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) ^ ((1 : ℝ) / 61)))

/-- Uniform `thm:rcsp-sqrt`. -/
def ThmRcspSqrtU : Prop :=
  ∃ c : ℝ, 0 < c ∧ UniformWithin (ι := Unit) (fun _ _ => True) (fun _ S =>
    (2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))))

/-- Uniform `cor:bounded`: one machine for all `r ≥ 1`, `d ≥ 2`. -/
def CorBoundedU : Prop :=
  ∃ c : ℝ, 0 < c ∧ UniformWithin (ι := {rd : ℕ × ℕ // 1 ≤ rd.1 ∧ 2 ≤ rd.2})
    (fun rd S => (∀ k, (S.scope k).card ≤ rd.1.1) ∧ ∀ x, S.dom x ≤ rd.1.2)
    (fun rd S => (2 : ℝ) ^ (c * S.m * rd.1.1 * Real.logb 2 rd.1.2 /
      Real.sqrt (Real.logb 2 (2 + S.m))))

/-- Uniform `cor:tensor`. -/
def CorTensorU : Prop :=
  ∃ c : ℝ, 0 < c ∧ UniformWithin (ι := Unit) (fun _ S => ReadTwice S) (fun _ S =>
    (2 : ℝ) ^ (c * varWidth S / Real.sqrt (Real.logb 2 (2 + varWidth S / S.maxWidth))))

/-! ## `cor:structured` -/

/-- The description of a matrix-product shape: the shape, then `p`, then for every constraint the
order of its scope. -/
def mpsNats (M : MPSShape) : List ℕ :=
  shapeNats M.S ++ [M.p] ++ (List.ofFn fun c => (M.ord c).map Fin.val).flatten

/-- An instruction of a program with factor queries as a list of numbers; the query of factor
`i` of constraint `c` at `(a, y, b)` is `5, c, i, a, y, b`. -/
def oinstrNats (M : MPSShape) : OInstr M.Query → List ℕ
  | .zero => [0]
  | .one => [1]
  | .neg i => [2, i]
  | .add i j => [3, i, j]
  | .mul i j => [4, i, j]
  | .query ⟨c, i, a, y, b⟩ => [5, c.val, i.val, a.val, y.val, b.val]

/-- Uniform `cor:structured`: one machine reads the description of a matrix-product shape and
writes a program of factor queries. -/
def CorStructuredU : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (TM : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (e : ℕ) (A : MPSAlg),
      Function.Injective enc ∧
      ∀ (M : MPSShape) (d : ℕ), 2 ≤ M.p → 2 ≤ d → M.S.Reduced → (∀ x, M.S.dom x ≤ d) →
        let T : ℝ := (2 : ℝ) ^ (c * M.S.totalWidth * Real.logb 2 M.p /
          Real.sqrt (Real.logb 2 (2 + M.S.totalWidth * Real.logb 2 M.p /
            Real.logb 2 (d * M.p ^ 2))))
        ((A M).length : ℝ) ≤ T ∧
        (∀ (R : Type) [CommRing R] (h : M.Query → R),
          (runO R h (A M)).getLast? = some (M.partitionFn R h)) ∧
        TM.OutputsWithinTime ((encNats (mpsNats M)).map enc)
          ((encNats ((A M).flatMap (oinstrNats M))).map enc)
          ((⌈T⌉₊ * ((encNats (mpsNats M)).length + 1)) ^ e)

end RingCSPSpecUniform
