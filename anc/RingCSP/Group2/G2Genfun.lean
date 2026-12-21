module

public import RingCSP.Rcsp.ThmRcspSqrt
public import RingCSP.Group2.GenfunPart4

@[expose] public section

namespace RingCSP.Group2

open RingCSPSpecGroup2 in
theorem cor_genfun : RingCSPSpecGroup2.CorGenfun := by
  obtain ⟨c₀, hc₀, A, hA⟩ := RingCSP.Rcsp.thm_rcsp_sqrt
  exact ⟨c₀, hc₀, A, fun S hS => ⟨hA S hS, fun s W _ _ =>
    ⟨fun f hf => partitionFn_mem_box hS f hf, truncMap_injOn _ _ _ (by unfold genN; omega),
      fun f hf P hP hrun => genfun_part4 (hA S hS) hS f hf P hP hrun⟩⟩⟩

end RingCSP.Group2
