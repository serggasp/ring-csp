module

public import RingCSP.SpecSpace4
public import RingCSP.Space.SpaceSqrt
public import RingCSP.Space.RRun
public import RingCSP.Group2.G2Bounded
public import RingCSP.Group2.G2Tensor

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace4

/-- **`cor:small-width`(`it:sw-bounded`)** in polynomial space. -/
theorem corBoundedSpace : CorBoundedSpace := by
  obtain ⟨c₀, hc₀, a, e, A, hA⟩ := RingCSP.Space.spaceRcspSqrt
  refine ⟨c₀, hc₀, a, e, A, fun r d hr hd S hS hcard hdom => ?_⟩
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
  have hpow : (2 : ℝ) ^ (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)))
      ≤ (2 : ℝ) ^ (c₀ * ((S.m : ℝ) * ((r : ℝ) * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ))))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have heq : c₀ * (S.m : ℝ) * (r : ℝ) * Real.logb 2 d / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ)))
      = c₀ * ((S.m : ℝ) * ((r : ℝ) * Real.logb 2 d) / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ)))) := by
    ring
  refine RingCSP.Space.RComputesWithin.mono (hA S hS) ?_ le_rfl
  rw [heq]
  exact hpow

/-- **`cor:small-width`(`it:sw-tensor`)** in polynomial space. -/
theorem corTensorSpace : CorTensorSpace := by
  obtain ⟨c₀, hc₀, a, e, A, hA⟩ := RingCSP.Space.spaceRcspSqrt
  refine ⟨2 * c₀, by linarith, a * 2 ^ e, e, A, fun S hS hR => ?_⟩
  have hL : S.totalWidth = 2 * RingCSPSpecGroup2.varWidth S :=
    RingCSP.Group2.totalWidth_eq_two_mul_varWidth S hR
  have hB : 1 ≤ S.maxWidth := RingCSP.Group2.one_le_maxWidth S hS
  have hV : 0 ≤ RingCSPSpecGroup2.varWidth S := by
    have := RingCSP.Group2.totalWidth_nonneg S
    linarith
  have hBpos : (0 : ℝ) < S.maxWidth := by linarith
  have hrate := RingCSP.Group2.rate_mul_le (k := 2) (L := RingCSPSpecGroup2.varWidth S)
    (B := S.maxWidth) (by norm_num) hV hBpos
  unfold RingCSP.Group2.rate at hrate
  have hexp : c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))
      ≤ 2 * c₀ * RingCSPSpecGroup2.varWidth S
        / Real.sqrt (Real.logb 2 (2 + RingCSPSpecGroup2.varWidth S / S.maxWidth)) := by
    rw [hL]
    calc c₀ * (2 * RingCSPSpecGroup2.varWidth S)
          / Real.sqrt (Real.logb 2 (2 + 2 * RingCSPSpecGroup2.varWidth S / S.maxWidth))
        = c₀ * ((2 * RingCSPSpecGroup2.varWidth S)
          / Real.sqrt (Real.logb 2 (2 + 2 * RingCSPSpecGroup2.varWidth S / S.maxWidth))) := by
          ring
      _ ≤ c₀ * (2 * (RingCSPSpecGroup2.varWidth S
          / Real.sqrt (Real.logb 2 (2 + RingCSPSpecGroup2.varWidth S / S.maxWidth)))) :=
          mul_le_mul_of_nonneg_left hrate hc₀.le
      _ = 2 * c₀ * RingCSPSpecGroup2.varWidth S
          / Real.sqrt (Real.logb 2 (2 + RingCSPSpecGroup2.varWidth S / S.maxWidth)) := by
          ring
  have hT : (2 : ℝ) ^ (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)))
      ≤ (2 : ℝ) ^ (2 * c₀ * RingCSPSpecGroup2.varWidth S
        / Real.sqrt (Real.logb 2 (2 + RingCSPSpecGroup2.varWidth S / S.maxWidth))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  -- register bound: 2 w + 1 ≤ 2 (w + 1), so (L+1)^e ≤ 2^e (w+1)^e
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hw1 : (0 : ℝ) ≤ RingCSPSpecGroup2.varWidth S + 1 := by linarith
  have hpoly : (2 * RingCSPSpecGroup2.varWidth S + 1 : ℝ) ^ e
      ≤ ((2 : ℝ) * (RingCSPSpecGroup2.varWidth S + 1)) ^ e :=
    pow_le_pow_left₀ (by linarith) (by linarith) e
  rw [mul_pow] at hpoly
  have hSp : (a : ℝ) * (S.totalWidth + 1) ^ e
      ≤ ((a * 2 ^ e : ℕ) : ℝ) * (RingCSPSpecGroup2.varWidth S + 1) ^ e := by
    rw [hL]
    push_cast
    calc (a : ℝ) * (2 * RingCSPSpecGroup2.varWidth S + 1) ^ e
        ≤ (a : ℝ) * ((2 : ℝ) ^ e * (RingCSPSpecGroup2.varWidth S + 1) ^ e) :=
          mul_le_mul_of_nonneg_left hpoly ha
      _ = (a : ℝ) * 2 ^ e * (RingCSPSpecGroup2.varWidth S + 1) ^ e := by ring
  exact RingCSP.Space.RComputesWithin.mono (hA S hS) hT hSp

end RingCSP.Space4
