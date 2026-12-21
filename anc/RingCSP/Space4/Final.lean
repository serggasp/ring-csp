module

public import RingCSP.Space4.SWSpace
public import RingCSP.Space4.StructSpace
public import RingCSP.Space4.LargeSpace
public import RingCSP.Space4.GenfunSpace
public import RingCSP.Space4.LinSparseSpace
public import RingCSP.Space4.CostsSpace
public import RingCSP.Space4.ImpliesReg
public import RingCSP.Space4.ImpliesBit
public import RingCSP.Space4.ImpliesTM
public import RingCSP.Space4.CircSpA
public import RingCSP.Space4.CircSpB

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpecSpace4

/-- `thm:circuits` in polynomial space: both parts. -/
theorem thmCircuitsSpace : ThmCircuitsSpace := ⟨circExactSpace, circApproxSpace⟩

/-- The space statements imply the time statements. -/
theorem impliesSpace4 : ImpliesSpace4 :=
  ⟨impliesBounded, impliesTensor, impliesStructured, impliesLarge, impliesGenfun,
    impliesGenfunBit, impliesCosts, impliesSparsify, impliesLinearSparseBit, impliesCircExact,
    impliesCircApprox⟩

/-! The final theorems have exactly the spec types. -/

example : RingCSPSpecSpace4.CorBoundedSpace := corBoundedSpace
example : RingCSPSpecSpace4.CorTensorSpace := corTensorSpace
example : RingCSPSpecSpace4.CorStructuredSpace := corStructuredSpace
example : RingCSPSpecSpace4.CorLargeConstraintsSpace := corLargeConstraintsSpace
example : RingCSPSpecSpace4.CorGenfunSpace := corGenfunSpace
example : RingCSPSpecSpace4.CorGenfunBitSpace := corGenfunBitSpace
example : RingCSPSpecSpace4.CorCostsSpace := corCostsSpace
example : RingCSPSpecSpace4.CorLinearSparsifySpace := corLinearSparsifySpace
example : RingCSPSpecSpace4.CorLinearSparseBitSpace := corLinearSparseBitSpace
example : RingCSPSpecSpace4.CircExactSpace := circExactSpace
example : RingCSPSpecSpace4.CircApproxSpace := circApproxSpace
example : RingCSPSpecSpace4.ThmCircuitsSpace := thmCircuitsSpace
example : RingCSPSpecSpace4.ImpliesSpace4 := impliesSpace4

/-! The time statements, re-derived from the space statements. -/

example : RingCSPSpecGroup2.CorBounded := impliesSpace4.1 corBoundedSpace
example : RingCSPSpecGroup2.CorTensor := impliesSpace4.2.1 corTensorSpace
example : RingCSPSpecGroup2.CorStructured := impliesSpace4.2.2.1 corStructuredSpace
example : RingCSPSpecA3.CorLargeConstraints := impliesSpace4.2.2.2.1 corLargeConstraintsSpace
example : RingCSPSpecGroup2.CorGenfun := impliesSpace4.2.2.2.2.1 corGenfunSpace
example : RingCSPSpecProg.CorGenfunBit := impliesSpace4.2.2.2.2.2.1 corGenfunBitSpace
example : RingCSPSpecCosts.CorCosts := impliesSpace4.2.2.2.2.2.2.1 corCostsSpace
example : RingCSPSpecCosts.CorLinearSparsify := impliesSpace4.2.2.2.2.2.2.2.1 corLinearSparsifySpace
example : RingCSPSpecCosts.CorLinearSparseBit :=
  impliesSpace4.2.2.2.2.2.2.2.2.1 corLinearSparseBitSpace
example : RingCSPSpecCircuits.CircExact := impliesSpace4.2.2.2.2.2.2.2.2.2.1 circExactSpace
example : RingCSPSpecCircuits.CircApprox := impliesSpace4.2.2.2.2.2.2.2.2.2.2 circApproxSpace

end RingCSP.Space4
