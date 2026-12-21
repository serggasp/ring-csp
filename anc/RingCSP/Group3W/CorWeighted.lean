module

public import RingCSP.Group3W.Runs
public import RingCSP.Group3W.MachinePolyT
public import RingCSP.Group3W.UnaryWidth
public import RingCSP.Group3.Bridge
public import RingCSP.Group3.FinalArith

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSPSpecGroup3 RingCSPSpecUniform

/-- **`cor:weighted`.** -/
theorem cor_weighted : RingCSPSpecGroup3.CorWeighted := by
  intro k hk δ hδ
  obtain ⟨s₀, c₁, e₁, K, hrun⟩ := wM_runs k (by omega) δ hδ
  obtain ⟨hP⟩ := wM_isPolyT k s₀
  obtain ⟨Γ, i1, i2, i3, i4, M, enc, C, q, hinj, hM⟩ :=
    RingCSP.Group3.stepped_singleTape (wM k s₀)
  obtain ⟨c', e', har⟩ := RingCSP.Group3.final_arith C q c₁ e₁ K δ
  refine ⟨Γ, i1, i2, i3, i4, M, enc, c', e', hinj, fun I hI hPI => ?_⟩
  obtain ⟨T, hT, hTle⟩ := hrun I hI hPI.1 hPI.2
  exact Relation.RelatesWithinSteps.mono (har (I.n + I.totalWidth) _ T hTle) (hM _ _ _ _ hT)

/-- **`cor:weighted`, "in particular": the weighted model count.** -/
theorem cor_weighted_model_count : RingCSPSpecGroup3.CorWeightedModelCount := by
  intro k hk δ hδ
  obtain ⟨Γ, i1, i2, i3, i4, M, enc, c, e, hinj, hW⟩ := cor_weighted k hk (δ / 2) (by positivity)
  refine ⟨Γ, i1, i2, i3, i4, M, enc, c, e, hinj, fun I hI hPI => ?_⟩
  obtain ⟨hF, h1, hnd⟩ := hPI
  have hL : I.totalWidth ≤ I.n := totalWidth_le_n I hI h1 hnd
  refine Relation.RelatesWithinSteps.mono ?_
    (hW I hI ⟨hF, fun cc hcc => by rw [h1 cc hcc]; omega⟩)
  unfold wBound
  have hexp : δ / 2 * (((I.n + I.totalWidth : ℕ) : ℝ)) ≤ δ * (I.n : ℝ) := by
    have : ((I.n + I.totalWidth : ℕ) : ℝ) ≤ 2 * (I.n : ℝ) := by
      push_cast
      have : (I.totalWidth : ℝ) ≤ I.n := by exact_mod_cast hL
      linarith
    nlinarith
  have hceil : ⌈(2 : ℝ) ^ (δ / 2 * (((I.n + I.totalWidth : ℕ) : ℝ)))⌉₊ ≤
      ⌈(2 : ℝ) ^ (δ * (I.n : ℝ))⌉₊ :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hceil)

end RingCSP.Group3W
