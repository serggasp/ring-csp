module

public import RingCSP.SpecWRate

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2

variable {Q Q' : Type}

/-- Add `k` to every operand index of an instruction. -/
def oshiftI (k : ℕ) : OInstr Q → OInstr Q
  | .zero => .zero
  | .one => .one
  | .neg i => .neg (i + k)
  | .add i j => .add (i + k) (j + k)
  | .mul i j => .mul (i + k) (j + k)
  | .query q => .query q

/-- Add `k` to every operand index of a program. -/
def oshift (k : ℕ) (P : List (OInstr Q)) : List (OInstr Q) := P.map (oshiftI k)

/-- Values of programs over `Q`: a ring element for every ring and every oracle. -/
abbrev OVal (Q : Type) : Type 1 := (R : Type) → [CommRing R] → (Q → R) → R

/-- The last result of `P` is `v`, over every commutative ring and every oracle. -/
def OComputes (P : List (OInstr Q)) (v : OVal Q) : Prop :=
  ∀ (R : Type) [CommRing R] (h : Q → R), (runO R h P).getLast? = some (v R h)

/-- Apply a unary instruction to the result of `P`. -/
def ounop (op : ℕ → OInstr Q) (P : List (OInstr Q)) : List (OInstr Q) := P ++ [op (P.length - 1)]

/-- `P`, then `Q` shifted, then `op` on their two results. -/
def obinop (op : ℕ → ℕ → OInstr Q) (P P' : List (OInstr Q)) : List (OInstr Q) :=
  P ++ oshift P.length P' ++ [op (P.length - 1) (P.length + P'.length - 1)]

section Lists

variable {ι : Type} (P : ι → List (OInstr Q))

/-- The sum of the results of `P i`, `i` in a list. -/
def osumProg : List ι → List (OInstr Q)
  | [] => [.zero]
  | i :: l => obinop .add (P i) (osumProg l)

/-- The product of the results of `P i`, `i` in a list. -/
def oprodProg : List ι → List (OInstr Q)
  | [] => [.one]
  | i :: l => obinop .mul (P i) (oprodProg l)

end Lists

/-- A natural number constant: `oNat (2q + b)` doubles `oNat q` and adds `1` if `b = 1`. -/
def oNat : ℕ → List (OInstr Q)
  | 0 => [.zero]
  | (n + 1) =>
    let P := oNat ((n + 1) / 2)
    let D := P ++ [.add (P.length - 1) (P.length - 1)]
    if (n + 1) % 2 = 1 then D ++ [.one, .add (D.length - 1) D.length] else D
decreasing_by omega

/-- An integer constant. -/
def oInt (z : ℤ) : List (OInstr Q) :=
  if 0 ≤ z then oNat z.toNat else ounop .neg (oNat (-z).toNat)

/-! ### Substitution of queries -/

/-- The prefix: register `0` is zero, then the programs `σ q` (last element of the list first). -/
def oPre (σ : Q' → List (OInstr Q)) : List Q' → List (OInstr Q)
  | [] => [.zero]
  | q :: l => oPre σ l ++ oshift (oPre σ l).length (σ q)

/-- The register that holds the result of `σ q₀` in `oPre σ qs` (`0` if `q₀ ∉ qs`). -/
def oLoc [DecidableEq Q'] (σ : Q' → List (OInstr Q)) (q₀ : Q') : List Q' → ℕ
  | [] => 0
  | q :: l => if q = q₀ then (oPre σ (q :: l)).length - 1 else oLoc σ q₀ l

/-- Translate an instruction over `Q'` behind a prefix of length `K`: shift the operands; a query
`q` becomes a copy `add (loc q) 0` of the register `loc q`. -/
def transQ (K : ℕ) (loc : Q' → ℕ) : OInstr Q' → OInstr Q
  | .zero => .zero
  | .one => .one
  | .neg i => .neg (i + K)
  | .add i j => .add (i + K) (j + K)
  | .mul i j => .mul (i + K) (j + K)
  | .query q => .add (loc q) 0

/-- Substitute the programs `σ q` for the queries of `P` (all queries of `P` should be in `qs`). -/
def oSubst [DecidableEq Q'] (σ : Q' → List (OInstr Q)) (qs : List Q') (P : List (OInstr Q')) :
    List (OInstr Q) :=
  oPre σ qs ++ P.map (transQ (oPre σ qs).length fun q => oLoc σ q qs)

end RingCSP.WR
