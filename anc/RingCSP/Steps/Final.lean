module

public import RingCSP.Steps.S01DualBasis
public import RingCSP.Steps.S02ThreeId
public import RingCSP.Steps.S03NormalOrd
public import RingCSP.Steps.S04ModesPairing
public import RingCSP.Steps.S07Locality
public import RingCSP.Steps.S11PiecesExplicit
public import RingCSP.Steps.S18Pieces
public import RingCSP.Steps.S25ProfileSum
public import RingCSP.Steps.S30ChecksB
public import RingCSP.Steps.S35ChecksA
public import RingCSP.Steps.E6Linkages
public import RingCSP.Steps.F7HamCsp

@[expose] public section

namespace RingCSP.Steps

open RingCSPSpecSteps

/-- All statements of `RingCSPSpecSteps`. -/
theorem steps_all :
    LemDualBasis ∧ LemLocality ∧ LemThreeIdentities ∧ LemNormalOrdering ∧ LemModesIntegral ∧
      LemPairing ∧ LemPiecesExplicit ∧ LemPieces ∧ LemProfileSum ∧ PropChecksA ∧ PropChecksB ∧
      PropLinkages ∧ PropHamCsp :=
  ⟨lemDualBasis, lemLocality, lemThreeIdentities, lemNormalOrdering, lemModesIntegral, lemPairing,
    lemPiecesExplicit, lemPieces, lemProfileSum, propChecksA, propChecksB, propLinkages, propHamCsp⟩

end RingCSP.Steps
