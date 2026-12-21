module

public import RingCSP.Sparse.HGPart
public import RingCSP.Sparse.HGCount

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem prop_hypergraph_sparsify : PropHypergraphSparsify := by
  intro V _ _ k ε hk hε0 hε1 H hH
  have hR₁ := CSRule_isCS (V := VP V k) k (hsP k ε)
  have hR₂ := HGDegRule_is (V := V) (hsDelta k ε)
  refine ⟨hsList k ε (csRule (V := VP V k) k (hsP k ε)) (degRule (V := V) (hsDelta k ε)) H,
    HGCount_len k ε hk hε0 hε1 _ hR₁ _ hR₂ H hH, ?_,
    (HGPart_part k ε hk hε0 hε1 _ hR₁ _ hR₂ H hH).1,
    (HGPart_part k ε hk hε0 hε1 _ hR₁ _ hR₂ H hH).2⟩
  intro x hx
  exact ⟨(HGPart_shape k ε hk hε0 hε1 _ hR₁ _ hR₂ H hH x hx).1,
    HGCount_edges k ε hk hε0 hε1 _ hR₁ _ hR₂ H hH x hx,
    (HGPart_shape k ε hk hε0 hε1 _ hR₁ _ hR₂ H hH x hx).2⟩

end RingCSP.Sparse
