module

public import RingCSP.Sparse3.HMTop
public import RingCSP.Sparse3.HMIsPoly
public import RingCSP.Sparse3.HBFrozen

@[expose] public section

namespace RingCSP.Sparse3

theorem HSFinal_main : RingCSPSpecSparsify2.PropHypergraphSparsifyTM := by
  obtain ⟨C, hC⟩ := HMTop_main
  refine ⟨8, hsTopM, C, HMIsPoly_hsTopM, fun N k s H hk hs hH => ?_⟩
  obtain ⟨hlen, hx, hpart, huniq⟩ := HBFrozen_main N k s H hk hs hH
  refine ⟨hsListL N k s H, hlen, fun x hx' => ?_, hpart, huniq, fun i => ?_⟩
  · obtain ⟨hp1, hv1, hnd, hE, hlenx, hdeg⟩ := hx x hx'
    refine ⟨hv1, fun E hE' => ?_, hlenx, hdeg⟩
    obtain ⟨hne, -, hlenE, hvE, hdisj⟩ := hE E hE'
    exact ⟨hne, (List.toFinset_card_le E).trans hlenE, hvE, hdisj⟩
  · obtain ⟨T, S, hR, hT, hS⟩ := hC N k s i H hk hs hH
    exact ⟨T, S, hR, hT, hS⟩

end RingCSP.Sparse3
