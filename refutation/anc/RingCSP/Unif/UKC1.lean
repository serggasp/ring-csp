module

public import RingCSP.Unif.UNodeMean
public import RingCSP.Unif.PcUBits
public import RingCSP.Unif.PcCTab

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSP.Rcsp Groundwork

/-- **K02.** -/
theorem exists_C1OK : ∃ c1 : ℕ, C1OK c1 := by
  obtain ⟨c1, hc1⟩ := piecesU_bits
  refine ⟨c1, fun lam hlam => piecesTab_eqU c1 lam (fun θ hθ a b ℓ x y u v => ?_)⟩
  have h := hc1 lam hlam θ hθ a b ℓ x y u v
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end RingCSP.Unif
