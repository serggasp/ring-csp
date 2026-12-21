module

public import RingCSP.Steps.S28TotalWidth
public import RingCSP.Steps.S29Settings

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps

theorem propChecksB : PropChecksB := by
  intro n k Δ nb g ℓ ρ Φ D hg grp hS hg2 hgn hgrp hL hρ i hi μ hμ
  obtain ⟨hw1, hw2⟩ := settings_widths n k Δ nb g ℓ ρ Φ D hg grp hS hg2 hgn hgrp hL hρ i hi μ hμ
  exact ⟨twidth_le n k Δ nb g ℓ ρ Φ D hg grp hS hg2 hgn hgrp hL hρ i hi μ hμ, hw1, hw2⟩

end RingCSP.Steps
