module

public import RingCSP.TspRand.RMDefs
public import RingCSP.Cont.TGen
public import RingCSP.Cont.IODecode

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp RingCSP.Cont.TM

/-- **R01.** -/
theorem decR_randWord (G : Digraph) (ρ : Fin G.arcs.length → Fin (2 * G.arcs.length)) :
    decR (RingCSPSpecTspRand.randWord G ρ) = ofDig (gW G (rhoList ρ)) := by
  have hdec : RingCSP.Group3.decNats (RingCSPSpecTspRand.randWord G ρ) = G.nats ++ rhoList ρ := by
    unfold RingCSPSpecTspRand.randWord rhoList
    rw [RingCSP.Group3.decNats_encNats]
  unfold decR
  rw [hdec, TGen.digRest]
  rfl

theorem rhoList_getD {M : ℕ} (ρ : Fin M → Fin (2 * M)) (i : ℕ) (hi : i < M) :
    (rhoList ρ).getD i 0 = (ρ ⟨i, hi⟩ : ℕ) := by
  unfold rhoList
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]

theorem rhoList_lt {M : ℕ} (ρ : Fin M → Fin (2 * M)) (i : ℕ) (hi : i < M) :
    (rhoList ρ).getD i 0 < 2 * M := by
  rw [rhoList_getD ρ i hi]
  exact (ρ ⟨i, hi⟩).isLt

end RingCSP.TspRand
