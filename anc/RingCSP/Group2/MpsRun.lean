module

public import RingCSP.Group2.G2MpsDefs

@[expose] public section

namespace RingCSP.Group2.Mps

open RingCSPSpec RingCSPSpecGroup2

variable (M : MPSShape)

theorem runO_map_transl (hp : 0 < M.p) (R : Type) [CommRing R] (h : M.Query → R)
    (P : List (Instr (plusShape M hp))) :
    runO R h (P.map (transl M hp)) = runSLP (plusShape M hp) R (fP M hp R h) P := by
  unfold runO runSLP
  rw [List.foldl_map]
  congr 1
  funext regs ins
  cases ins <;> rfl

end RingCSP.Group2.Mps
