module

public import RingCSP.Unif.UKMono
public import RingCSP.Unif.UKSqrt
public import RingCSP.Group2.G2Bounded
public import RingCSP.Group2.G2Mono

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSP.Rcsp Groundwork

private theorem UKBounded_exp_le (c₀ : ℝ) (hc₀ : 0 < c₀) (r d : ℕ) (hd : 2 ≤ d) (S : Shape)
    (hS : S.Reduced) (hcard : ∀ k, (S.scope k).card ≤ r) (hdom : ∀ x, S.dom x ≤ d) :
    (2 : ℝ) ^ (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)))
      ≤ (2 : ℝ) ^ (c₀ * S.m * r * Real.logb 2 d / Real.sqrt (Real.logb 2 (2 + S.m))) := by
  have hm : 0 < S.m := hS.1
  have hBone : 1 ≤ S.maxWidth := RingCSP.Group2.one_le_maxWidth S hS
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hlog : 0 ≤ Real.logb 2 (d : ℝ) := Real.logb_nonneg (by norm_num) hd1
  have hX : ∀ k : Fin S.m, S.cwidth k ≤ (r : ℝ) * Real.logb 2 d := fun k =>
    (RingCSP.Group2.cwidth_le_card_mul_logb S hdom k).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard k) hlog)
  have hBX : S.maxWidth ≤ (r : ℝ) * Real.logb 2 d :=
    RingCSP.Group2.maxWidth_le_of_cwidth_le S hm hX
  have hL0 : 0 ≤ S.totalWidth := RingCSP.Group2.totalWidth_nonneg S
  have hLm : S.totalWidth ≤ (S.m : ℝ) * S.maxWidth :=
    RingCSP.Group2.totalWidth_le_m_mul_maxWidth S
  have hBpos : 0 < S.maxWidth := by linarith
  have h1 : RingCSP.Group2.rate S.totalWidth S.maxWidth
      ≤ RingCSP.Group2.rate ((S.m : ℝ) * S.maxWidth) S.maxWidth :=
    RingCSP.Group2.rate_mono_L hL0 hLm hBpos
  rw [RingCSP.Group2.rate_mul_self _ hBpos.ne'] at h1
  unfold RingCSP.Group2.rate at h1
  have hden : 0 ≤ Real.sqrt (Real.logb 2 (2 + (S.m : ℝ))) := Real.sqrt_nonneg _
  have h2 : (S.m : ℝ) * S.maxWidth / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ)))
      ≤ (S.m : ℝ) * ((r : ℝ) * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ))) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBX (Nat.cast_nonneg _)) hden
  have hexp : c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))
      ≤ c₀ * ((S.m : ℝ) * ((r : ℝ) * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ)))) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hc₀.le
  have heq : c₀ * (S.m : ℝ) * (r : ℝ) * Real.logb 2 d / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ)))
      = c₀ * ((S.m : ℝ) * ((r : ℝ) * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ)))) := by
    ring
  rw [heq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- **K06.** -/
theorem corBoundedU : CorBoundedU := by
  obtain ⟨c, hc, e, he⟩ := thmRcspSqrtU
  refine ⟨c, hc, e, uniform_mono he ?_⟩
  rintro ⟨⟨r, d⟩, hr, hd⟩ S hS ⟨hcard, hdom⟩
  exact ⟨(), trivial, UKBounded_exp_le c hc r d hd S hS hcard hdom⟩

end RingCSP.Unif
