module

public import RingCSP.Sparse.QRIndep
public import RingCSP.Sparse.QRSame

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem lem_partition : LemPartition := by
  intro V hF hD R H T hR hT
  -- the fingerprint of a run is a fixed point of the run at time `T` (QR3)
  have hfp : ∀ X : Finset V, runN R H (runN R H X T).1 T = runN R H X T :=
    fun X => QRSame_fp R H T hT X T
  have hind : ∀ I : Finset V, IsIndep H I → (runN R H I T).1 ⊆ I ∧ IsIndep (runN R H I T).2 I :=
    fun I hI => QRIndep_run R hR H I hI T
  refine ⟨?_, ?_, ?_⟩
  · intro I
    constructor
    · intro hI
      refine ⟨(runN R H I T).1, congrArg Prod.fst (hfp I), (hind I hI).1, ?_⟩
      rw [congrArg Prod.snd (hfp I)]
      exact (hind I hI).2
    · rintro ⟨S, -, hSI, hIS⟩
      intro E hE hEI
      obtain ⟨E', hE', hE'E⟩ :=
        QRRun_up R H S 0 T (Nat.zero_le T) E (by simpa [runN] using hE)
      exact hIS E' hE' (hE'E.trans hEI)
  · intro I S S' hS hSI hIS hS' hSI' hIS'
    have h1 := QRSame_closed R H T hT S I hS hSI hIS
    have h2 := QRSame_closed R H T hT S' I hS' hSI' hIS'
    have e1 := congrArg Prod.fst (h1 T)
    have e2 := congrArg Prod.fst (h2 T)
    rw [hS] at e1
    rw [hS'] at e2
    exact e1.symm.trans e2
  · intro I hI
    have h := hfp I
    refine ⟨congrArg Prod.fst h, (hind I hI).1, ?_⟩
    rw [congrArg Prod.snd h]
    exact (hind I hI).2

end RingCSP.Sparse
