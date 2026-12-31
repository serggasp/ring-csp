module

public import RingCSP.SpecSpaceLogW

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpace

variable {Q : Type}

/-- `register d := (register i)^k` (binary method, most significant bit first); `d ≠ i`. -/
def rPowInto (d i k : ℕ) : List (RInstr Q) :=
  .one d :: (Nat.bits k).reverse.flatMap fun b =>
    if b then [.mul d d d, .mul d d i] else [.mul d d d]

/-- `register d := k` (as a ring element; binary method with `register t := 1`); `d ≠ t`. -/
def rNatInto (d t k : ℕ) : List (RInstr Q) :=
  .one t :: .zero d :: (Nat.bits k).reverse.flatMap fun b =>
    if b then [.add d d d, .add d d t] else [.add d d d]

/-- The Fourier sum `u · Σ_{p<r} y_p^{r−e} · (value of P p)` into register `0` (see the header). -/
def rFourier (R r e u : ℕ) (P : ℕ → List (RInstr Q)) (pt : ℕ → Q) : List (RInstr Q) :=
  .zero R :: ((List.range r).flatMap fun p =>
      (List.range R).map RInstr.zero ++ P p ++ [.query (R + 1) (pt p)] ++
        rPowInto (R + 2) (R + 1) (r - e) ++ [.mul (R + 2) (R + 2) 0, .add R R (R + 2)]) ++
    rNatInto (R + 1) (R + 3) u ++ [.mul R R (R + 1), .zero 0, .add 0 0 R]

/-- The inverse of the odd number `r` modulo `2^ν`, as a natural number below `2^ν`. -/
def invOdd (ν r : ℕ) : ℕ := ((r : ZMod (2 ^ ν))⁻¹).val

/-- Rename the queries of a register program. -/
def rMapQ {Q' : Type} (g : Q → Q') : List (RInstr Q) → List (RInstr Q') :=
  List.map fun
    | .zero d => .zero d
    | .one d => .one d
    | .neg d i => .neg d i
    | .add d i j => .add d i j
    | .mul d i j => .mul d i j
    | .query d q => .query d (g q)

end RingCSP.SpaceLogW
