module

public import RingCSP.Steps.E5Count
public import RingCSP.Steps.E7MemPolyT
public import RingCSP.Cont.HDown
public import RingCSP.Cont.TMMemRuns
public import RingCSP.Cont.TMLink

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM

/-- Every linkage set of `𝒮_ω` lies in the arc range. -/
theorem E6_memW_sub (G : Digraph) (ω : ℕ → ℤ) (S : Finset ℕ) (h : memW G ω S) :
    S ⊆ range G.arcs.length := by
  rcases h with h | ⟨k, hk, -⟩
  · rw [h]
    exact empty_subset _
  · exact linkElig_subset G k S hk

/-- Downward closure of `𝒮_ω`, through the shifted weights and `memH`. -/
theorem E6_memW_down (G : Digraph) (hwf : G.WellFormed) (ω : ℕ → ℤ) (hω : SetInj G ω)
    (S T : Finset ℕ) (hS : memW G ω S) (hTS : T ⊆ S) : memW G ω T := by
  have hwf' : (reweight G (shiftW G ω)).WellFormed := reweight_wf G hwf (shiftW G ω)
  have hinj' := classInj_shift G ω hω
  have hcard : ∀ k S₁ S₂, LinkElig (reweight G (shiftW G ω)) k S₁ →
      LinkElig (reweight G (shiftW G ω)) k S₂ → S₁.card = S₂.card :=
    fun k S₁ S₂ h1 h2 => linkElig_card _ hwf' k S₁ S₂ h1 h2
  have hS' := (memW_shift G hwf ω S).1 hS
  have hsub : S ⊆ range (reweight G (shiftW G ω)).arcs.length := by
    rw [(reweight_n G (shiftW G ω)).2]
    exact E6_memW_sub G ω S hS
  have hmemH : memH (reweight G (shiftW G ω)) S = true :=
    (memH_iff_memW _ hwf' hinj' hcard S).2 hS'
  have hT : memH (reweight G (shiftW G ω)) T = true :=
    memH_downClosed _ hwf' S T hsub hTS hmemH
  exact (memW_shift G hwf ω T).2 ((memH_iff_memW _ hwf' hinj' hcard T).1 hT)

open Classical in
theorem propLinkages : PropLinkages := by
  refine ⟨fun G hwf ω hω => ⟨fun S T hS hTS => E6_memW_down G hwf ω hω S T hS hTS,
    fun hn => count_memW G hwf ω hω hn⟩, ?_⟩
  obtain ⟨c, hc⟩ := memHM_runs
  refine ⟨memHM, c, memHM_isPolyT, ?_⟩
  intro x q hwf hinj _hnd hq
  have hcard : ∀ k S₁ S₂, LinkElig (toDig x.1) k S₁ → LinkElig (toDig x.1) k S₂ →
      S₁.card = S₂.card :=
    fun k S₁ S₂ h1 h2 => linkElig_card _ hwf k S₁ S₂ h1 h2
  have hdec : decide (memW (toDig x.1) (fun i => (arcC (toDig x.1) i : ℤ)) q.toFinset) =
      memHB (toDig x.1) q.toFinset := by
    rw [memHB_eq]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    exact (memH_iff_memW (toDig x.1) hwf hinj hcard q.toFinset).symm
  obtain ⟨T, S, hrun, hT, hS⟩ := hc x q hwf hq
  rw [← hdec] at hrun
  exact ⟨T, S, hrun, hT, hS⟩

end RingCSP.Steps
