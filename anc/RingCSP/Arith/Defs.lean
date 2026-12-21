module

public import RingCSP.SpecArithCircuits
public import RingCSP.Unif.ShapeDefs

@[expose] public section

namespace RingCSP.Arith

open RingCSPSpec RingCSPSpecUniform RingCSPSpecArithCircuits RingCSP.Rcsp

/-- An instruction of `S` as a gate (`eval c y` is the input `X_{(c,y)}`). -/
def toGate {S : Shape} : Instr S → Gate S
  | .zero => .zero
  | .one => .one
  | .neg i => .neg i
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .eval c y => .input c y

/-- A program of `S` as a circuit. -/
def toCirc (S : Shape) (P : List (Instr S)) : Circuit S := P.map toGate

/-- All operands of an oracle instruction are below `U`. -/
def OArgsBelow {O : Type} (U : ℕ) : OInstr O → Prop
  | .zero => True
  | .one => True
  | .neg i => i < U
  | .add i j => i < U ∧ j < U
  | .mul i j => i < U ∧ j < U
  | .eval _ => True

/-- Placed after `b` instructions, every operand of instruction `k` of `P` is below its own index
`b + k`. -/
def PosOK {O : Type} (b : ℕ) (P : List (OInstr O)) : Prop :=
  ∀ (k : ℕ) (hk : k < P.length), OArgsBelow (b + k) P[k]

end RingCSP.Arith
