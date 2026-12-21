module

public import RingCSP.SpecLastB
public import RingCSP.LastB.NegShiftUp
public import RingCSP.LastB.NegBounded
public import RingCSP.LastB.NegLaurent
public import RingCSP.Group2.G2Genfun

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem remNegCostsGenfun : RemNegCostsGenfun := by
  obtain ⟨c, hc, A, hA⟩ := RingCSP.Group2.cor_genfun
  refine ⟨c, hc, A, fun S hS => ⟨(hA S hS).1, fun s W hs hW g hg => ?_⟩⟩
  have hf : Bounded S s (2 * W) (fun c y => shiftUp W (g c y)) :=
    fun c y => shiftUp_bounded (g c y) (hg c y)
  have hCG := (hA S hS).2 s (2 * W) hs (by omega)
  refine ⟨hCG.1 _ hf, fun P hP hrun => ?_⟩
  have hPf : P = partitionFn S _ (fun c y => shiftUp W (g c y)) := hCG.2.2 _ hf P hP hrun
  have hneg : ∀ c y, NegExpLe W (g c y) :=
    fun c y e he i => ((hg c y).1 e he i).1
  have hL := (remNegCostsLaurent S s W g hneg).2
  rw [hPf, hL, Nat.cast_mul, ← mul_assoc, tPow_neg_mul, one_mul]

end RingCSP.LastB
