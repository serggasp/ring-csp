module

public import RingCSP.Front.FrontDefs
public import ToTuring.PolyT

@[expose] public section

namespace RingCSP.Front

open Algolean.Problems.SAT Groundwork

/-- A literal is written as `(polarity, name)`. -/
instance instEncLiteral : Enc (Literal Variable) :=
  ⟨fun l => Enc.toV (RingCSP.Front.Literal.pol l, l.name)⟩

/-- A code symbol is written as its number `symIdx s`. -/
instance instEncCodeSymbol : Enc CodeSymbol := ⟨fun s => Enc.toV (symIdx s)⟩

/-- The front end on the input word: `none` if `w` is not the code of a formula; otherwise
`(hasEmpty F, n in unary, ren F)` with `n = nVars F`. -/
def frontW (w : List Bool) : Option (Bool × List Unit × RCNF) :=
  (decodeWord w).map fun F => (hasEmpty F, List.replicate (nVars F) (), ren F)

/-- The output map of `EthFalse`: `[true]` for count `0`, `[]` for a positive count. -/
def ethOut (N : ℕ) : List Bool := if N = 0 then [true] else []

end RingCSP.Front
