module

public import RingCSP.Steps.LinkDefs
public import RingCSP.Cont.WLex
public import RingCSP.Cont.HMember

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont

theorem memH_iff_memW (G : Digraph) (hwf : G.WellFormed)
    (hinj : ClassInj G (fun i => (arcC G i : ℤ)))
    (hcard : ∀ k S S', LinkElig G k S → LinkElig G k S' → S.card = S'.card) (S : Finset ℕ) :
    memH G S = true ↔ memW G (fun i => (arcC G i : ℤ)) S := by
  classical
  have hcast : ∀ T : Finset ℕ, ∑ i ∈ T, (arcC G i : ℤ) = ((setWt (arcC G) T : ℕ) : ℤ) := by
    intro T
    unfold setWt
    exact (Nat.cast_sum _ _).symm
  have hmemH : memH G S = true ↔ (S = ∅ ∨ ∃ k : HClass, LinkElig G k S ∧
      ∀ S', LinkElig G k S' → setWt (hWt G) S ≤ setWt (hWt G) S') := by
    unfold memH IsCanon
    exact decide_eq_true_iff
  rw [hmemH]
  unfold memW
  constructor
  · rintro (h | ⟨k, hk1, hk2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨k, hk1, ?_⟩
      intro S' hS'
      show ∑ i ∈ S, (arcC G i : ℤ) ≤ ∑ i ∈ S', (arcC G i : ℤ)
      rw [hcast S, hcast S']
      have hle : setWt (hWt G) S ≤ setWt (hWt G) S' := hk2 S' hS'
      have hS1 : S ⊆ range G.arcs.length := hk1.1.1
      have hS2 : S' ⊆ range G.arcs.length := hS'.1.1
      have hnat : setWt (arcC G) S ≤ setWt (arcC G) S' := by
        by_contra hc
        have hc' : setWt (arcC G) S' < setWt (arcC G) S := not_le.mp hc
        have h2 : setWt (hWt G) S' < setWt (hWt G) S :=
          (lexWt_lt_iff (G.arcs.length * 2 ^ G.arcs.length) G.arcs.length (arcC G) le_rfl
            S' S hS2 hS1).mpr (Or.inl hc')
        omega
      exact_mod_cast hnat
  · rintro (h | ⟨k, hk1, hk2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨k, hk1, ?_⟩
      intro S' hS'
      have hS1 : S ⊆ range G.arcs.length := hk1.1.1
      have hS2 : S' ⊆ range G.arcs.length := hS'.1.1
      have hab : setWt (arcC G) S ≤ setWt (arcC G) S' := by
        have h3 : ∑ i ∈ S, (arcC G i : ℤ) ≤ ∑ i ∈ S', (arcC G i : ℤ) := hk2 S' hS'
        rw [hcast S, hcast S'] at h3
        exact_mod_cast h3
      rcases lt_trichotomy (setWt (arcC G) S) (setWt (arcC G) S') with hlt | heq | hgt
      · exact le_of_lt ((lexWt_lt_iff (G.arcs.length * 2 ^ G.arcs.length) G.arcs.length
          (arcC G) le_rfl S S' hS1 hS2).mpr (Or.inl hlt))
      · have hsum : ∑ i ∈ S, (arcC G i : ℤ) = ∑ i ∈ S', (arcC G i : ℤ) := by
          rw [hcast S, hcast S']
          exact_mod_cast heq
        have hSS : S = S' := hinj S hS1 S' hS2 (hcard k S S' hk1 hS') hsum
        exact le_of_eq (congrArg (setWt (hWt G)) hSS)
      · exact absurd hab (not_le.mpr hgt)

end RingCSP.Steps
