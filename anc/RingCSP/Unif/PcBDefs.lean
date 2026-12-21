module

public import RingCSP.Unif.PcCDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

/-- The rational operations. -/
def QOps : ROps ℚ := ringOps ℚ fun k => (k : ℚ)⁻¹

/-- The partition with index `i` in `partsL E`. -/
def ppartP (E i : ℕ) : Nat.Partition E := toPart E (ppart E i)

/-- A homogeneous vector of weight `E` as an element of `V`. -/
noncomputable def toV (E : ℕ) (v : List ℚ) : V :=
  ∑ i ∈ Finset.range (partsL E).length, C (v.getD i 0) * tpowM (ppart E i : Multiset ℕ)

/-- A graded vector as an element of `V`. -/
noncomputable def gtoV (a : List (List ℚ)) : V := ∑ w ∈ Finset.range a.length, toV w (a.getD w [])

/-- A vector of weight `E` has one entry per partition of `E`. -/
def GoodV (E : ℕ) (v : List ℚ) : Prop := v.length = (partsL E).length

/-- A graded vector with components of weights `0, …, W`. -/
def GoodG (W : ℕ) (a : List (List ℚ)) : Prop := a.length = W + 1 ∧ ∀ w ≤ W, GoodV w (a.getD w [])

/-- A truncated symbol as an element of `Sym`. -/
noncomputable def toSym (E T : ℕ) (S : List ℚ) : Sym :=
  ∑ π ∈ Finset.range (symIdx E T).length,
    C (S.getD π 0) * (((symAt E T π).1.map that).prod * ((symAt E T π).2.map dhat).prod)

end RingCSP.Unif
