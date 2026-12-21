module

public import RingCSP.Sparse3.HMCore
public import RingCSP.Sparse3.HMParse

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork RingCSPSpecUniform RingCSPSpecSparsify2

theorem HMTop_main : ∃ C : ℕ, ∀ (N k s i : ℕ) (H : List (List ℕ)), 2 ≤ k → 1 ≤ s → HsWF N k H →
    ∃ T S : ℕ, hsTopM.Runs (encNats (N :: k :: s :: i :: hgNats H)) T S
        (encNats (hsPairNats (hsListL N k s H)[i]?)) ∧
      T ≤ C * ⌈(2 : ℝ) ^ ((N + k : ℝ) / s)⌉₊ *
        (N + (encNats (N :: k :: s :: i :: hgNats H)).length + 2) ^ (8 * k) ∧
      S ≤ C * (N + (encNats (N :: k :: s :: i :: hgNats H)).length + 2) ^ (8 * k) := by
  obtain ⟨C, hC⟩ := HMCore_main
  refine ⟨C, fun N k s i H hk hs hH => ?_⟩
  obtain ⟨T, S, hR, hT, hS⟩ := hC N k s i H hk hs hH
  have hI : Stepped.mapIn hsDec hsCoreM |>.Runs
      (encNats (N :: k :: s :: i :: hgNats H)) T S (hsListL N k s H)[i]? := by
    refine Stepped.mapIn_runs ?_
    rw [HMParse_dec]
    exact hR
  refine ⟨T, S, ?_, hT, hS⟩
  unfold hsTopM
  exact Stepped.mapOut_runs (f := fun o => RingCSPSpecUniform.encNats (RingCSPSpecSparsify2.hsPairNats o)) hI

end RingCSP.Sparse3
