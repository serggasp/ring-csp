module

public import RingCSP.Costs.CostDefs
public import RingCSP.Costs.CostRuns
public import RingCSP.Costs.LinParse
public import RingCSP.Costs.LinWF
public import RingCSP.Costs.LinSem
public import RingCSP.Costs.LinPost
public import RingCSP.Costs.LinSize

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

theorem linM_runs (k : ℕ) (hk : 1 ≤ k) (c₀ s : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k' s₀ c e : ℕ) (K : ℝ), ∀ I : LInst, I.WellFormed s →
      (I.F.filter fun cl => k < cl.length).length ≤ c₀ * I.n →
      ∃ T : ℕ, (linM s k' s₀).Runs (encNats I.nats) T (c * ((encNats I.nats).length + 1) ^ e)
          (encNats (I.outNats s)) ∧
        (T : ℝ) + 1 ≤ 2 ^ (δ / 2 * (I.n : ℝ) + K) := by
  obtain ⟨k', s₀, c₁, e₁, K, h⟩ := costM_runs k hk c₀ s (δ / 2) (by positivity)
  obtain ⟨a, b, hsz⟩ := preA_size s
  refine ⟨k', s₀, c₁ * (a + 1) ^ e₁, b * e₁, K, ?_⟩
  intro I hI hlong
  set J := toPInst s I with hJ
  have hlong' : (J.F.filter fun cl => k < cl.length).length ≤ c₀ * (J.n + J.totalWidth) := by
    rw [hJ, toPInst_totalWidth]
    exact hlong.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  obtain ⟨T, hrun, htime⟩ := h J (toPInst_wellFormed s I hI)
    (fun cc hcc => (toPInst_width s I cc hcc).trans hk) hlong'
  refine ⟨T, ?_, ?_⟩
  · unfold linM
    rw [← postA_pairs (I.outNats s), ← outNats_toPInst s I hI]
    refine Stepped.mapOut_runs (Stepped.mapIn_runs ?_)
    rw [preA_eq s I hI]
    refine hrun.mono le_rfl ?_
    have h1 := hsz I hI
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    calc ((encNats J.nats).length + 1) ^ e₁
        ≤ ((a + 1) * ((encNats I.nats).length + 1) ^ b) ^ e₁ := by
          refine Nat.pow_le_pow_left ?_ _
          have : 1 ≤ ((encNats I.nats).length + 1) ^ b := Nat.one_le_pow _ _ (by omega)
          nlinarith
      _ = (a + 1) ^ e₁ * ((encNats I.nats).length + 1) ^ (b * e₁) := by rw [mul_pow, ← pow_mul]
  · have hn : J.n + J.totalWidth = I.n + I.n := by rw [hJ, toPInst_totalWidth]; rfl
    rw [hn] at htime
    refine htime.trans (le_of_eq ?_)
    congr 1
    push_cast
    ring

end RingCSP.Costs
