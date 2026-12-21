module

public import RingCSP.SpecSpace
public import RingCSP.Unif.UNodeDefs

@[expose] public section

namespace RingCSP.Space

open RingCSPSpec RingCSPSpecSpace RingCSP.Unif

/-- Run a register program from the registers `regs`. -/
def rrunFrom {Q R : Type} [CommRing R] (env : Q → R) (regs : ℕ → R) (P : List (RInstr Q)) :
    ℕ → R :=
  P.foldl (rstep env) regs

/-! ### Integer constants (Horner) -/

/-- Horner steps into register `r` (the value `1` in register `r + 1`), bits most significant
first. -/
def rHorner {Q : Type} (r : ℕ) : List Bool → List (RInstr Q)
  | [] => []
  | x :: bs => (if x then [.add r r r, .add r r (r + 1)] else [.add r r r]) ++ rHorner r bs

/-- The natural number `k` into register `r` (uses `r + 1`). -/
def rNat {Q : Type} (k r : ℕ) : List (RInstr Q) :=
  if k = 0 then [.zero r] else .one r :: .one (r + 1) :: rHorner r (Nat.bits k).reverse.tail

/-- The integer `z` into register `r` (uses `r + 1`). -/
def rConst {Q : Type} (z : ℤ) (r : ℕ) : List (RInstr Q) :=
  if 0 ≤ z then rNat z.toNat r else rNat z.natAbs r ++ [.neg r r]

/-! ### Sums and products of children -/

/-- The sum (`isMul = false`) or product of the children `0, …, a-1` into register `r`;
`E k r'` evaluates child `k` into register `r'`. -/
def rComb {Q : Type} (E : ℕ → ℕ → List (RInstr Q)) (isMul : Bool) (a r : ℕ) :
    List (RInstr Q) :=
  if a = 0 then [if isMul then .one r else .zero r]
  else E 0 r ++ (List.range (a - 1)).flatMap fun k =>
    E (k + 1) (r + 1) ++ [if isMul then .mul r r (r + 1) else .add r r (r + 1)]

end RingCSP.Space

namespace RingCSPSpecSpace.RInstr

/-- The destination register of an instruction (field notation `ins.dest`). -/
def dest {Q : Type} : RInstr Q → ℕ
  | .zero d => d
  | .one d => d
  | .neg d _ => d
  | .add d _ _ => d
  | .mul d _ _ => d
  | .query d _ => d

end RingCSPSpecSpace.RInstr

namespace RingCSP.Unif.UTree

open RingCSPSpecSpace

variable {Node O : Type} (T : UTree Node O)

/-- Depth-first evaluation of `n` with fuel `f` into register `r` (registers `r … r+f+1`). -/
def remitF : ℕ → Node → ℕ → List (RInstr O)
  | 0, n, r =>
    match T.kind n with
    | .const => RingCSP.Space.rConst (T.cval n) r
    | .eval => [.query r (T.ev n)]
    | .prod => [.one r]
    | _ => [.zero r]
  | f + 1, n, r =>
    match T.kind n with
    | .sum => RingCSP.Space.rComb (fun k r' => remitF f (T.child n k) r') false (T.arity n) r
    | .prod => RingCSP.Space.rComb (fun k r' => remitF f (T.child n k) r') true (T.arity n) r
    | .const => RingCSP.Space.rConst (T.cval n) r
    | .eval => [.query r (T.ev n)]
    | .choose => remitF f (T.child n (T.argminIdx n)) r

end RingCSP.Unif.UTree

namespace RingCSP.Space

open RingCSPSpec RingCSPSpecSpace RingCSP.Unif

/-! ### The uniform tree as a register algorithm -/

/-- A register instruction over the tree queries as an instruction of `S` (an invalid query
becomes `zero d`). -/
def toRInstr (S : Shape) : RInstr UO → RInstr (SQuery S)
  | .zero d => .zero d
  | .one d => .one d
  | .neg d i => .neg d i
  | .add d i j => .add d i j
  | .mul d i j => .mul d i j
  | .query d q =>
    if h : q.1 < S.m then .query d ⟨⟨q.1, h⟩, assignOf S ⟨q.1, h⟩ q.2⟩ else .zero d

/-- The register program of the uniform tree (fuel: the height of the root). -/
def rprogU (c1 x0 : ℕ) (sd : SData) : List (RInstr UO) :=
  (uTree c1).remitF ((uTree c1).height (top x0 sd)) (top x0 sd) 0

/-- The register algorithm. -/
def ralgU (c1 x0 : ℕ) : RAlg := fun S => (rprogU c1 x0 (sdata S)).map (toRInstr S)

end RingCSP.Space
