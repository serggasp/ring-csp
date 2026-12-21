module

public import RingCSP.SpecSteps
public import RingCSP.Rcsp.PcC1Claim
public import RingCSP.Rcsp.PcC2Phi
public import RingCSP.Rcsp.PcT1Lemma10

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

theorem lemModesIntegral : LemModesIntegral := by
  unfold LemModesIntegral
  intro a ha r f hf
  exact claim1 ha r hf

theorem lemPairing : LemPairing := by
  unfold LemPairing
  exact ⟨fun f hf => Phi_Lam hf, fun h f hf b hb => vop_Phi f b h hf hb⟩

end RingCSP.Steps
