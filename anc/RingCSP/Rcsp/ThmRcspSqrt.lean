module

public import RingCSP.Rcsp.ThmRcspSqrtOfPieces
public import RingCSP.Rcsp.PcA5Spec

@[expose] public section

namespace RingCSP.Rcsp

theorem thm_rcsp_sqrt : RingCSPSpec.ThmRcspSqrt := by
  obtain ⟨c₀, DP, h⟩ := pieces_spec
  exact thm_rcsp_sqrt_of_pieces c₀ DP h

end RingCSP.Rcsp
