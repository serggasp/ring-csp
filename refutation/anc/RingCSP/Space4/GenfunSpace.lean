module

public import RingCSP.SpecSpace4
public import RingCSP.Space.SpaceSqrt
public import RingCSP.Group2.G2Genfun

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace4

/-- **`cor:genfun`** (unit costs) in polynomial space. -/
theorem corGenfunSpace : CorGenfunSpace := by
  obtain ⟨c, hc, a, e, A, hA⟩ := RingCSP.Space.spaceRcspSqrt
  refine ⟨c, hc, a, e, A, fun S hS => ⟨hA S hS, fun s W _ _ => ?_⟩⟩
  have hN : 1 ≤ genN S s W := by unfold genN; omega
  refine ⟨fun f hf => RingCSP.Group2.partitionFn_mem_box hS f hf,
    RingCSP.Group2.truncMap_injOn _ _ _ hN, ?_⟩
  intro f hf P hP hrun
  have hZ : rrun (fun q : SQuery S => truncMap s (genN S s W) (S.m * W) (f q.1 q.2)) (A S) 0
      = truncMap s (genN S s W) (S.m * W) (RingCSPSpec.partitionFn S _ f) := by
    rw [RingCSP.Group2.map_partitionFn (truncMap s (genN S s W) (S.m * W)) f]
    exact (hA S hS).2.2 (TruncRing s (genN S s W) (S.m * W))
      (fun q : SQuery S => truncMap s (genN S s W) (S.m * W) (f q.1 q.2))
  exact RingCSP.Group2.truncMap_injOn s (genN S s W) (S.m * W) hN hP
    (RingCSP.Group2.partitionFn_mem_box hS f hf) (hrun.symm.trans hZ)

end RingCSP.Space4
