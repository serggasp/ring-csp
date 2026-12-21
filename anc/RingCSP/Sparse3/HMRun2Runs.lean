module

public import RingCSP.Sparse3.HMDefs
public import RingCSP.ContSp.WhileRuns

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork

private theorem HMRun2Runs_size (Δ : ℕ) (x : List ℕ) (st : List ℕ × List (List ℕ)) :
    size (Δ, x, st) = size Δ + size x + size st := by
  show size Δ + (size x + size st) = size Δ + size x + size st
  omega

private theorem HMRun2Runs_fixed (Δ : ℕ) (g : List (List ℕ)) (x : List ℕ) (t : ℕ)
    (hn : degRuleL Δ (run2L Δ g x t).1 (run2L Δ g x t).2 = none) :
    ∀ m, run2L Δ g x (t + m) = run2L Δ g x t := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : run2L Δ g x (t + (m + 1)) = run2StepL Δ x (run2L Δ g x (t + m)) := by
      unfold run2L
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
    rw [e, ih]
    unfold run2StepL
    rw [hn]

private theorem HMRun2Runs_step (Δ : ℕ) (g : List (List ℕ)) (x : List ℕ) (t : ℕ) :
    run2L Δ g x (t + 1) = run2StepL Δ x (run2L Δ g x t) := by
  unfold run2L
  rw [Function.iterate_succ_apply']

private theorem HMRun2Runs_stop_body (Δ : ℕ) (x : List ℕ) (st : List ℕ × List (List ℕ))
    (hn : degRuleL Δ st.1 st.2 = none) : run2Body (Δ, x, st) = .inr st := by
  simp only [run2Body, hn]

private theorem HMRun2Runs_some_body (Δ : ℕ) (x : List ℕ) (st : List ℕ × List (List ℕ)) (v : ℕ)
    (hv : degRuleL Δ st.1 st.2 = some v) :
    run2Body (Δ, x, st) = .inl (Δ, x, run2StepL Δ x st) := by
  simp only [run2Body, hv]

/-- The last round: from a state where the degree rule has stopped. -/
private theorem HMRun2Runs_stop (Δ : ℕ) (g : List (List ℕ)) (x : List ℕ) (B t : ℕ)
    (hn : degRuleL Δ (run2L Δ g x t).1 (run2L Δ g x t).2 = none)
    (hb : size (run2L Δ g x t) ≤ B) :
    run2M.Runs (Δ, x, run2L Δ g x t) 2 (size Δ + size x + B + 3) (run2L Δ g x t) := by
  have h1 := Stepped.ofFun_runs run2Body (Δ, x, run2L Δ g x t)
  rw [HMRun2Runs_stop_body Δ x (run2L Δ g x t) hn] at h1
  have h2 := RingCSP.ContSp.whileM_stop (Stepped.ofFun run2Body) h1
  have hz := HMRun2Runs_size Δ x (run2L Δ g x t)
  have hΔ : 1 ≤ size Δ := by rw [size_nat]; omega
  have hx : 1 ≤ size x := by rw [size_list]; omega
  refine h2.mono (by norm_num) ?_
  simp only [size_inr] at *
  omega

/-- One round with a query: the body moves to the state at `t + 1`. -/
private theorem HMRun2Runs_round (Δ : ℕ) (g : List (List ℕ)) (x : List ℕ) (B t T' S' : ℕ)
    (c : List ℕ × List (List ℕ))
    (hv : degRuleL Δ (run2L Δ g x t).1 (run2L Δ g x t).2 ≠ none)
    (hb : size (run2L Δ g x t) ≤ B) (hb' : size (run2L Δ g x (t + 1)) ≤ B)
    (h' : run2M.Runs (Δ, x, run2L Δ g x (t + 1)) T' S' c)
    (hS' : S' ≤ size Δ + size x + B + 3) :
    run2M.Runs (Δ, x, run2L Δ g x t) (T' + 2) (size Δ + size x + B + 3) c := by
  obtain ⟨v, hv'⟩ : ∃ v, degRuleL Δ (run2L Δ g x t).1 (run2L Δ g x t).2 = some v := by
    rcases h'' : degRuleL Δ (run2L Δ g x t).1 (run2L Δ g x t).2 with _ | v
    · exact absurd h'' hv
    · exact ⟨v, rfl⟩
  have hbody := HMRun2Runs_some_body Δ x (run2L Δ g x t) v hv'
  have h1 := Stepped.ofFun_runs run2Body (Δ, x, run2L Δ g x t)
  rw [hbody, ← HMRun2Runs_step Δ g x t] at h1
  have h2 := RingCSP.ContSp.whileM_cont (Stepped.ofFun run2Body) h1 h'
  have hz := HMRun2Runs_size Δ x (run2L Δ g x t)
  have hz' := HMRun2Runs_size Δ x (run2L Δ g x (t + 1))
  have hΔ : 1 ≤ size Δ := by rw [size_nat]; omega
  have hx : 1 ≤ size x := by rw [size_list]; omega
  refine h2.mono (by omega) ?_
  simp only [size_inl] at *
  omega

theorem HMRun2Runs_main : ∃ C : ℕ, ∀ (Δ : ℕ) (g : List (List ℕ)) (x : List ℕ) (T₀ B : ℕ),
    degRuleL Δ (run2L Δ g x T₀).1 (run2L Δ g x T₀).2 = none →
    (∀ t ≤ T₀, size (run2L Δ g x t) ≤ B) →
    ∃ T S : ℕ, run2M.Runs (Δ, x, ([], g)) T S (run2L Δ g x T₀) ∧
      T ≤ C * (T₀ + 1) ∧ S ≤ C * (size Δ + size x + B + 1) := by
  refine ⟨2, ?_⟩
  intro Δ g x T₀ B hstop hB
  -- the claim, downwards from `T₀`: from the state at `t` with `t + d = T₀`
  have key : ∀ d t, t + d = T₀ → run2M.Runs (Δ, x, run2L Δ g x t) (2 * (d + 1))
      (size Δ + size x + B + 3) (run2L Δ g x T₀) := by
    intro d
    induction d with
    | zero =>
      intro t ht
      have htT : t = T₀ := by omega
      rw [htT]
      exact (HMRun2Runs_stop Δ g x B T₀ hstop (hB T₀ le_rfl)).mono (by omega) le_rfl
    | succ d ih =>
      intro t ht
      by_cases hn : degRuleL Δ (run2L Δ g x t).1 (run2L Δ g x t).2 = none
      · have hfix := HMRun2Runs_fixed Δ g x t hn (d + 1)
        rw [show t + (d + 1) = T₀ from ht] at hfix
        rw [hfix]
        exact (HMRun2Runs_stop Δ g x B t hn (hB t (by omega))).mono (by omega) le_rfl
      · have ih' := ih (t + 1) (by omega)
        exact (HMRun2Runs_round Δ g x B t _ _ _ hn (hB t (by omega))
          (hB (t + 1) (by omega)) ih' le_rfl).mono (by omega) le_rfl
  have h := key T₀ 0 (by omega)
  have e : run2L Δ g x 0 = ([], g) := rfl
  rw [e] at h
  have hΔ : 1 ≤ size Δ := by rw [size_nat]; omega
  have hx : 1 ≤ size x := by rw [size_list]; omega
  exact ⟨2 * (T₀ + 1), size Δ + size x + B + 3, h, le_rfl, by omega⟩

end RingCSP.Sparse3
