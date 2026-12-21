module

public import RingCSP.Costs.CostDefs

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

theorem kronI_wellFormed (s β : ℕ) (I : PInst) (hI : I.WellFormed s) : (kronI s β I).WellFormed := by
  obtain ⟨hF, hC⟩ := hI
  refine ⟨hF, ?_⟩
  intro c hc
  simp only [kronI, List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  obtain ⟨h1, h2, h3, -⟩ := hC c' hc'
  exact ⟨h1, h2, by simp [h3]⟩

theorem kronI_totalWidth (s β : ℕ) (I : PInst) : (kronI s β I).totalWidth = I.totalWidth := by
  simp [WInst.totalWidth, PInst.totalWidth, kronI, List.map_map, Function.comp_def]

theorem kronI_width (s β k : ℕ) (I : PInst) (h : ∀ cc ∈ I.C, cc.scope.length ≤ k) :
    ∀ cc ∈ (kronI s β I).C, cc.scope.length ≤ k := by
  intro cc hcc
  simp only [kronI, List.mem_map] at hcc
  obtain ⟨c, hc, rfl⟩ := hcc
  exact h c hc

end RingCSP.Costs
