module

public import RingCSP.SpecLastB
public import RingCSP.LastB.SignedComb
public import RingCSP.LastB.NegArith
public import RingCSP.SpaceLogW2

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem corSignedMinMaxLogW : CorSignedMinMaxLogW := by
  obtain ⟨c, hc, A₀, hA⟩ := RingCSP.SpaceLogW2.corGenfunMinMaxLogW
  unfold CorSignedMinMaxLogW
  refine ⟨2 * c * 2 ^ c, mul_pos (mul_pos (by norm_num) hc)
    (Real.rpow_pos_of_pos (by norm_num) c), fun S W => A₀ S (2 * W), ?_⟩
  intro S hS W hW
  obtain ⟨hcorr, htime, hspace⟩ := hA S hS (2 * W) (by omega)
  have hL : (0 : ℝ) ≤ S.totalWidth := RingCSP.SpaceLogW2.GenfunMinMax_totalWidth_nonneg S hS
  have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  refine ⟨fun cost hcost f hf => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hcorr (shiftCosts S W cost) (shiftCosts_le hcost) f hf
    rw [h1, h2]
    exact ⟨sMinCost_eq hcost, sMaxCost_eq hcost⟩
  · have h1 := htime
    push_cast at h1
    exact h1.trans (negArith_time c S.totalWidth (W : ℝ) S.maxWidth hc hL hW1)
  · have h1 := hspace
    push_cast at h1
    exact h1.trans (negArith_space c S.totalWidth (W : ℝ) hc hL hW1)

end RingCSP.LastB
