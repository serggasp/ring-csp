module

public import RingCSP.Steps.E2Reweight

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont

theorem E3_arcC_shift (G : Digraph) (ω : ℕ → ℤ) (i : ℕ) (hi : i < G.arcs.length) :
    (arcC (reweight G (shiftW G ω)) i : ℤ) = ω i + ∑ j ∈ range G.arcs.length, |ω j| := by
  have hK : |ω i| ≤ ∑ j ∈ range G.arcs.length, |ω j| :=
    Finset.single_le_sum (f := fun j => |ω j|) (fun j _ => abs_nonneg _) (mem_range.2 hi)
  have hnn : 0 ≤ ω i + ∑ j ∈ range G.arcs.length, |ω j| := by
    have := neg_abs_le (ω i)
    linarith
  rw [arcC_reweight G (shiftW G ω) i hi]
  unfold shiftW
  exact Int.toNat_of_nonneg hnn

theorem E3_sum_shift (G : Digraph) (ω : ℕ → ℤ) (S : Finset ℕ) (hS : S ⊆ range G.arcs.length) :
    ∑ i ∈ S, (arcC (reweight G (shiftW G ω)) i : ℤ) =
      ∑ i ∈ S, ω i + (S.card : ℤ) * ∑ j ∈ range G.arcs.length, |ω j| := by
  rw [Finset.sum_congr rfl (fun i hi => E3_arcC_shift G ω i (mem_range.1 (hS hi))),
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

theorem memW_shift (G : Digraph) (hwf : G.WellFormed) (ω : ℕ → ℤ) (S : Finset ℕ) :
    memW G ω S ↔
      memW (reweight G (shiftW G ω)) (fun i => (arcC (reweight G (shiftW G ω)) i : ℤ)) S := by
  unfold memW
  constructor
  · rintro (h | ⟨k, hk1, hk2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨k, (linkElig_reweight G _ k S).2 hk1, ?_⟩
      intro S' hS'
      have hS'G : LinkElig G k S' := (linkElig_reweight G _ k S').1 hS'
      have hc : S.card = S'.card := linkElig_card G hwf k S S' hk1 hS'G
      have h1 := E3_sum_shift G ω S (linkElig_subset G k S hk1)
      have h2 := E3_sum_shift G ω S' (linkElig_subset G k S' hS'G)
      have h3 : ∑ i ∈ S, ω i ≤ ∑ i ∈ S', ω i := hk2 S' hS'G
      show ∑ i ∈ S, (arcC (reweight G (shiftW G ω)) i : ℤ) ≤
        ∑ i ∈ S', (arcC (reweight G (shiftW G ω)) i : ℤ)
      rw [h1, h2, hc]
      linarith
  · rintro (h | ⟨k, hk1, hk2⟩)
    · exact Or.inl h
    · have hG : LinkElig G k S := (linkElig_reweight G _ k S).1 hk1
      refine Or.inr ⟨k, hG, ?_⟩
      intro S' hS'
      have hS'G' : LinkElig (reweight G (shiftW G ω)) k S' := (linkElig_reweight G _ k S').2 hS'
      have hc : S.card = S'.card := linkElig_card G hwf k S S' hG hS'
      have h1 := E3_sum_shift G ω S (linkElig_subset G k S hG)
      have h2 := E3_sum_shift G ω S' (linkElig_subset G k S' hS')
      have h3 : ∑ i ∈ S, (arcC (reweight G (shiftW G ω)) i : ℤ) ≤
          ∑ i ∈ S', (arcC (reweight G (shiftW G ω)) i : ℤ) := hk2 S' hS'G'
      rw [h1, h2, hc] at h3
      linarith

theorem classInj_shift (G : Digraph) (ω : ℕ → ℤ) (hω : SetInj G ω) :
    ClassInj (reweight G (shiftW G ω)) (fun i => (arcC (reweight G (shiftW G ω)) i : ℤ)) := by
  have hlen : (reweight G (shiftW G ω)).arcs.length = G.arcs.length := (reweight_n G _).2
  intro S hS T hT hcard hsum
  rw [hlen] at hS hT
  have hsum' : ∑ i ∈ S, (arcC (reweight G (shiftW G ω)) i : ℤ) =
      ∑ i ∈ T, (arcC (reweight G (shiftW G ω)) i : ℤ) := hsum
  rw [E3_sum_shift G ω S hS, E3_sum_shift G ω T hT, ← hcard] at hsum'
  exact hω S hS T hT (by linarith)

end RingCSP.Steps
