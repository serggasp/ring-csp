module

public import RingCSP.SpecLastB
public import RingCSP.LastB.NegShift
public import RingCSP.LastB.NegLaurent
public import RingCSP.LastB.NegGenfun
public import RingCSP.LastB.NegGenfunBit
public import RingCSP.LastB.SignedCounts
public import RingCSP.LastB.SignedMinMax
public import RingCSP.LastB.SosReps
public import RingCSP.LastB.SosOdd
public import RingCSP.LastB.SosSqrt
public import RingCSP.LastB.SosEps
public import RingCSP.LastB.SosPack
public import RingCSP.LastB.BondMono
public import RingCSP.LastB.BondCount
public import RingCSP.LastB.BondClause

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecLastB

/-- The factors of an `MPSShape` are factor tables of each constraint (definitional). -/
theorem mpsRealise : MPSRealise := by
  intro M R _ H
  exact ⟨fun q => H q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2, fun _ _ => rfl⟩

theorem remBondTwo : RemBondTwo := fun R _ _ hr =>
  ⟨parity_bond R hr, clause_bond R hr, exactlyOne_bond R hr, atMostOne_bond R hr,
    fun t a s => clausePow_bond R hr t a s, fun h hh g => minCount_bond R hr h hh g⟩

theorem remNegativeCosts : RemNegativeCosts :=
  ⟨remNegCostsShift, remNegCostsLaurent, remNegCostsGenfun, remNegCostsGenfunBit,
    corSignedCountsLogW, corSignedMinMaxLogW⟩

theorem remSumSquares : RemSumSquares :=
  ⟨remSosConstant, remSosComplexEps, remSosEpsAsymp, remSosBeta, remSosSigmaOdd, remSosSqrtNegOne,
    remSosCharTwo, sosAttained, remSumSquaresPack⟩

theorem lastB : LastB :=
  ⟨remNegativeCosts, remSumSquares, mpsRealise, hasBondDimMono, remBondTwo⟩

end RingCSP.LastB
