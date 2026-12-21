module

public import RingCSP.SpecSteps
public import VariableBound.Search.Defs

@[expose] public section

namespace RingCSP.Steps

open PaddedDescent.F

/-- One round of the search, capped by the pad (as in `searchD`). -/
def stepS (pad : List Unit) (evX : List (List ℕ) → ℤ) (fam : List (List ℕ)) (m nb β rb tb : ℕ)
    (L : List (List ℕ)) : List (List ℕ) :=
  cap pad [] (VariableBound.roundD evX fam m nb β rb tb L)

/-- The state before round `j`. -/
def stateAt (pad : List Unit) (evX : List (List ℕ) → ℤ) (fam : List (List ℕ)) (m nb β rb tb : ℕ)
    (j : ℕ) : List (List ℕ) :=
  (List.range j).foldl (fun L _ => stepS pad evX fam m nb β rb tb L) (cap pad [] [])

/-- The lists on which the rounds `0, …, r̄ - 1` evaluate the oracle. -/
def queriesD (pad : List Unit) (evX : List (List ℕ) → ℤ) (fam : List (List ℕ)) (m nb β rb tb : ℕ) :
    List (List (List ℕ)) :=
  (List.range rb).flatMap fun j =>
    if evX (stateAt pad evX fam m nb β rb tb j) = 0 then [stateAt pad evX fam m nb β rb tb j]
    else stateAt pad evX fam m nb β rb tb j ::
      fam.map fun l => stateAt pad evX fam m nb β rb tb j ++ [l]

end RingCSP.Steps
