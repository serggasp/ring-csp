module

public import RingCSP.Value.SdV
public import RingCSP.Value.WidthFacts
public import RingCSP.Value.RateArith

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

/-- **V17c.** -/
theorem vLam_le (c : ℝ) (hc : 0 < c) (r d : ℕ) (hr : 1 ≤ r) (hd : 2 ≤ d) :
    ∃ Cl : ℕ, ∀ (h : ℕ) (I : VInst), 1 ≤ h → I.WellFormed → (∀ k ∈ I.dom, k ≤ d) →
      (∀ c ∈ I.C, c.scope.length ≤ r) →
      1 ≤ vLam c h I ∧ (vLam c h I : ℝ) ≤ Cl * (2 : ℝ) ^ ((c + 1) * vRate r d h) := by
  obtain ⟨A, hA⟩ := vN_bound r d hd
  obtain ⟨C, hC1, hC⟩ := poly_le_rate r d hr hd A
  refine ⟨2 * C, fun h I hh hI hdom hsc => ?_⟩
  have hv : 0 ≤ vRate r d h := vRate_nonneg r d h (by omega)
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((c + 1) * vRate r d h) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) hv)
  have hC1' : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  have hsplit : (2 : ℝ) ^ ((c + 1) * vRate r d h)
      = (2 : ℝ) ^ (c * vRate r d h) * (2 : ℝ) ^ (vRate r d h) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  cases hp : vPrepT (h, toVT I) with
  | inl b =>
    rw [vLam_inl hp]
    refine ⟨le_rfl, ?_⟩
    push_cast
    have h2 : (1 : ℝ) ≤ 2 * C := by linarith
    have := one_le_mul_of_one_le_of_one_le h2 hpow1
    linarith
  | inr p =>
    obtain ⟨-, hR, -, hpe⟩ := vPrepT_inr hp
    have hvalid : p.sd.Valid := by
      have h1 := sdV_valid (toVT I).2.1 (toVT I).2.2 _ (toVT_wf I hI) hR
      rw [hpe]
      exact h1
    have hred : (shapeOfSD p.sd).Reduced := shapeOfSD_reduced _ hvalid
    obtain ⟨hcard, hdomS, hm⟩ := vS_bounds r d h hd I hI hdom hsc p hp
    have hT : TsqU c (shapeOfSD p.sd) ≤ (2 : ℝ) ^ (c * vRate r d h) :=
      tsq_le c hc r d h hr hd _ hred hcard hdomS hm
    have hTpos : 0 < TsqU c (shapeOfSD p.sd) := Real.rpow_pos_of_pos (by norm_num) _
    have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * vRate r d h) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hc.le hv)
    have h1 : ((⌈TsqU c (shapeOfSD p.sd)⌉₊ : ℕ) : ℝ) < TsqU c (shapeOfSD p.sd) + 1 :=
      Nat.ceil_lt_add_one hTpos.le
    have h2 : ((⌈TsqU c (shapeOfSD p.sd)⌉₊ : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (c * vRate r d h) := by
      linarith
    have hc1 : 1 ≤ ⌈TsqU c (shapeOfSD p.sd)⌉₊ := Nat.one_le_ceil_iff.mpr hTpos
    have hN' : (p.N : ℝ) + 1 ≤ C * (2 : ℝ) ^ (vRate r d h) := by
      have hN := hA h I hh hI hdom hsc p hp
      have h4 : ((p.N + 1 : ℕ) : ℝ) ≤ ((A * h ^ 3 : ℕ) : ℝ) := by exact_mod_cast hN
      have h3 := hC h hh
      push_cast at h3 h4
      linarith
    rw [vLam_inr hp]
    refine ⟨Nat.mul_pos (by omega) (Nat.succ_pos _), ?_⟩
    push_cast
    calc (⌈TsqU c (shapeOfSD p.sd)⌉₊ : ℝ) * ((p.N : ℝ) + 1)
        ≤ (2 * (2 : ℝ) ^ (c * vRate r d h)) * (C * (2 : ℝ) ^ (vRate r d h)) :=
          mul_le_mul h2 hN' (by positivity) (by positivity)
      _ = 2 * C * (2 : ℝ) ^ ((c + 1) * vRate r d h) := by
          rw [hsplit]
          ring

end RingCSP.Value
