module

public import RingCSP.SpecSpace2

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecSpace2
variable {Γ : Type} [Inhabited Γ] [Fintype Γ]

/-- Every configuration of the run is reachable from the initial one. -/
theorem cfgAt_reflTransGen (M : Cslib.Turing.SingleTapeTM Γ) (l : List Γ) (i : ℕ) (c : M.Cfg)
    (h : cfgAt M l i = some c) :
    Relation.ReflTransGen M.TransitionRelation (M.initCfg l) c := by
  induction i generalizing c with
  | zero =>
    simp only [cfgAt, Option.some.injEq] at h
    subst h
    exact Relation.ReflTransGen.refl
  | succ i ih =>
    simp only [cfgAt, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, hstep⟩ := h
    exact Relation.ReflTransGen.tail (ih a ha) hstep

/-- A bound on all reachable configurations is a space bound. -/
theorem runsInSpace_of_reach (M : Cslib.Turing.SingleTapeTM Γ) (l : List Γ) (s : ℕ)
    (h : ∀ c : M.Cfg, Relation.ReflTransGen M.TransitionRelation (M.initCfg l) c →
      Cslib.Turing.SingleTapeTM.Cfg.spaceUsed M c ≤ s) :
    RunsInSpace M l s := by
  intro i c hc
  exact h c (cfgAt_reflTransGen M l i c hc)

theorem RunsInSpace.mono {M : Cslib.Turing.SingleTapeTM Γ} {l : List Γ} {s s' : ℕ}
    (h : RunsInSpace M l s) (hs : s ≤ s') : RunsInSpace M l s' := by
  intro i c hc
  exact le_trans (h i c hc) hs

theorem OutputsWithinTimeSpace.mono {M : Cslib.Turing.SingleTapeTM Γ} {l l' : List Γ}
    {t t' s s' : ℕ} (h : OutputsWithinTimeSpace M l l' t s) (ht : t ≤ t') (hs : s ≤ s') :
    OutputsWithinTimeSpace M l l' t' s' := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨Relation.RelatesWithinSteps.mono ht h1, RunsInSpace.mono h2 hs⟩

end RingCSP.Space2
