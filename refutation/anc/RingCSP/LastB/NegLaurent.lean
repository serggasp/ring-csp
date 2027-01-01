module

public import RingCSP.SpecLastB
public import RingCSP.LastB.NegShift
public import RingCSP.LastB.NegShiftUp

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem remNegCostsLaurent : RemNegCostsLaurent := by
  intro S s W g hg
  have hfun : ∀ c y, toLaurent s (shiftUp W (g c y)) = tPow s W * g c y :=
    fun c y => toLaurent_shiftUp (g c y) (hg c y)
  refine ⟨hfun, ?_⟩
  have hmap : toLaurent s (partitionFn S _ fun c y => shiftUp W (g c y))
      = partitionFn S _ fun c y => toLaurent s (shiftUp W (g c y)) := by
    simp only [partitionFn, map_sum, map_prod]
  rw [hmap]
  simp only [hfun]
  rw [remNegCostsShift S (MvLaurent s) (tPow s W) g, tPow_pow]

end RingCSP.LastB
