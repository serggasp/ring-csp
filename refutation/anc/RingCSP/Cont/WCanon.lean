module

public import RingCSP.Cont.WDefs

@[expose] public section

namespace RingCSP.Cont

open Finset

theorem canon_sub {κ : Type} (u : ℕ) (Elig : κ → Finset ℕ → Prop) (w : ℕ → ℕ)
    (hsub : ∀ k S, Elig k S → S ⊆ range u)
    (hinj : ∀ S T, S ⊆ range u → T ⊆ range u → setWt w S = setWt w T → S = T)
    (k k' : κ) (S T : Finset ℕ) (hS : IsCanon Elig w k S) (hTS : T ⊆ S) (hT : Elig k' T)
    (hrep : ∀ T', Elig k' T' → Elig k ((S \ T) ∪ T')) : IsCanon Elig w k' T := by
  refine ⟨hT, fun T' hT' => ?_⟩
  have h1 : setWt w S ≤ setWt w ((S \ T) ∪ T') := hS.2 _ (hrep T' hT')
  have h2 : setWt w ((S \ T) ∪ T') ≤ setWt w (S \ T) + setWt w T' := by
    unfold setWt
    have := Finset.sum_union_inter (s₁ := S \ T) (s₂ := T') (f := w)
    omega
  have h3 : setWt w (S \ T) + setWt w T = setWt w S := by
    unfold setWt
    exact Finset.sum_sdiff hTS
  omega

end RingCSP.Cont
