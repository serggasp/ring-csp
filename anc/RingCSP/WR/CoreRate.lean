module

public import RingCSP.WR.CoreProg
public import RingCSP.WR.ArithCore
public import RingCSP.WR.ArithSmall
public import RingCSP.WR.Brute
public import RingCSP.Rcsp.ThmRcspSqrt

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

theorem core_rate (k : ℕ) (hk : 2 ≤ k) : ∃ c : ℝ, 0 < c ∧
    ∀ (Q : Type) (n ν : ℕ) (ψ : Fml) (w : Wts Q n), 1 ≤ ν → WfL k n [ψ] →
      ∃ P : List (OInstr Q), (P.length : ℝ) ≤ wrBound c n ν ∧ WRCorrect P ν n ψ w := by
  obtain ⟨c₀, hc₀, A₀, hA⟩ := RingCSP.Rcsp.thm_rcsp_sqrt
  obtain ⟨c₁, hc₁, n₀, h₁⟩ := arith_core k hk c₀ hc₀
  obtain ⟨c₂, hc₂, h₂⟩ := arith_small n₀
  refine ⟨max c₁ c₂, lt_max_of_lt_left hc₁, ?_⟩
  intro Q n ν ψ w hν hψ
  by_cases hn : n₀ ≤ n
  · obtain ⟨hn', hcost⟩ := h₁ n ν hn hν
    obtain ⟨hcor, hlen⟩ := coreProg_ok A₀ c₀ hc₀ hA hk hn' hν ψ hψ w
    exact ⟨_, (hlen.trans hcost).trans (wrBound_mono_c (le_max_left _ _) n ν), hcor⟩
  · refine ⟨bruteProg n ψ w, ?_, bruteProg_correct n ν ψ w⟩
    calc ((bruteProg n ψ w).length : ℝ) ≤ (bruteCost n : ℝ) := by
          exact_mod_cast length_bruteProg_le n ψ w
      _ ≤ wrBound c₂ n ν := h₂ n ν (by omega) hν
      _ ≤ _ := wrBound_mono_c (le_max_right _ _) n ν

end RingCSP.WR
