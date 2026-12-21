module

public import RingCSP.Unif.UKC1
public import RingCSP.Unif.UKStructPolyT
public import RingCSP.Unif.UKStructRuns
public import RingCSP.Unif.UPTabPolyT
public import RingCSP.Unif.UNCorrect
public import RingCSP.Group2.G2Structured
public import RingCSP.Group2.MpsRun
public import RingCSP.Group2.MpsWidth
public import RingCSP.Group3.Bridge

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSP.Rcsp Groundwork

/-- The time arithmetic. -/
private theorem UKStructured_arith (C q e' : ℕ) : ∃ e : ℕ, ∀ X L t Sz : ℕ, 2 ≤ X → L ≤ X →
    t ≤ X ^ e' → Sz ≤ X ^ e' →
    C * (q * (t + 1) * (L + Sz + 1) ^ q + L + 1) ^ 2 ≤ X ^ e := by
  set K := C * (q * 3 ^ q + 2) ^ 2 with hK
  refine ⟨(e' + 1) * (K + 2 * q + 2), fun X L t Sz hX hL ht hSz => ?_⟩
  set Y := X ^ (e' + 1) with hY
  have hXY : X ≤ Y := Nat.le_self_pow (by omega) X
  have hX1 : 1 ≤ X := by omega
  have hY1 : X ^ e' ≤ Y := Nat.pow_le_pow_right hX1 (by omega)
  have hY2 : 2 ≤ Y := le_trans hX hXY
  have h1 : t + 1 ≤ Y := by
    have : X ^ e' * 2 ≤ Y := by
      rw [hY, pow_succ]; exact Nat.mul_le_mul_left _ hX
    have : 1 ≤ X ^ e' := Nat.one_le_pow _ _ (by omega)
    omega
  have h2 : L + Sz + 1 ≤ 3 * Y := by omega
  have h3 : (L + Sz + 1) ^ q ≤ 3 ^ q * Y ^ q := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left h2 q
  have h4 : q * (t + 1) * (L + Sz + 1) ^ q ≤ q * 3 ^ q * Y ^ (q + 1) := by
    calc q * (t + 1) * (L + Sz + 1) ^ q ≤ q * Y * (3 ^ q * Y ^ q) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h3
      _ = q * 3 ^ q * Y ^ (q + 1) := by ring
  have hYq : Y ≤ Y ^ (q + 1) := Nat.le_self_pow (by omega) Y
  have h5 : q * (t + 1) * (L + Sz + 1) ^ q + L + 1 ≤ (q * 3 ^ q + 2) * Y ^ (q + 1) := by
    nlinarith
  have h6 : C * (q * (t + 1) * (L + Sz + 1) ^ q + L + 1) ^ 2 ≤ K * Y ^ (2 * q + 2) := by
    calc _ ≤ C * ((q * 3 ^ q + 2) * Y ^ (q + 1)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 2)
      _ = K * Y ^ (2 * q + 2) := by rw [hK]; ring
  have h7 : K ≤ Y ^ K := by
    calc K ≤ 2 ^ K := (Nat.lt_two_pow_self).le
      _ ≤ Y ^ K := Nat.pow_le_pow_left hY2 K
  calc _ ≤ K * Y ^ (2 * q + 2) := h6
    _ ≤ Y ^ K * Y ^ (2 * q + 2) := Nat.mul_le_mul_right _ h7
    _ = X ^ ((e' + 1) * (K + 2 * q + 2)) := by rw [hY, ← pow_add, ← pow_mul]; ring_nf

/-- **K14.** -/
theorem corStructuredU : CorStructuredU := by
  obtain ⟨c1, hc1⟩ := exists_C1OK
  obtain ⟨cp, htab⟩ := polyT_tab c1
  obtain ⟨x0, c, hc, e', hruns⟩ := UMs_runs c1 hc1 cp
  obtain ⟨hP⟩ := UMs_isPolyT c1 cp x0 htab
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C, q, hinj, hTM⟩ :=
    RingCSP.Group3.stepped_singleTape (UMs c1 cp x0)
  obtain ⟨e, har⟩ := UKStructured_arith C q e'
  refine ⟨3 * c, by positivity, Γ, i1, i2, i3, i4, TM, enc, e, algS c1 x0, hinj,
    fun M d hp2 hd2 hS hd => ?_⟩
  have hp : 0 < M.p := by omega
  have hR := RingCSP.Group2.Mps.plusShape_reduced M hp hp2 hS
  obtain ⟨hlen, t, Sz, ht, hSz, hrun⟩ := hruns M hp hp2 hS
  obtain ⟨hcorr, -⟩ := progU_correct c1 hc1 x0 _ hR
  have hAM : algS c1 x0 M = ((progU c1 x0 (sdata (RingCSP.Group2.Mps.plusShape M hp))).map
      (toInstr (RingCSP.Group2.Mps.plusShape M hp))).map (RingCSP.Group2.Mps.transl M hp) := by
    simp [algS, hp]
  have hTle : TsqU c (RingCSP.Group2.Mps.plusShape M hp) ≤
      (2 : ℝ) ^ (3 * c * M.S.totalWidth * Real.logb 2 M.p /
        Real.sqrt (Real.logb 2 (2 + M.S.totalWidth * Real.logb 2 M.p /
          Real.logb 2 (d * M.p ^ 2)))) := by
    unfold TsqU
    refine RingCSP.Group2.structured_arith hc (RingCSP.Group2.totalWidth_nonneg _)
      (RingCSP.Group2.one_le_maxWidth _ hR)
      (RingCSP.Group2.Mps.totalWidth_plusShape_le M hp hp2 hS)
      (RingCSP.Group2.Mps.maxWidth_plusShape_le M hp hS hd2 hd)
      (RingCSP.Group2.totalWidth_nonneg _) ?_
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hp)]
    norm_num
    exact_mod_cast hp2
  intro T
  refine ⟨?_, fun R _ h => ?_, ?_⟩
  · have : ((algS c1 x0 M).length : ℝ) =
        ((progU c1 x0 (sdata (RingCSP.Group2.Mps.plusShape M hp))).length : ℝ) := by
      rw [hAM, List.length_map, List.length_map]
    rw [this]
    exact hlen.trans hTle
  · rw [hAM, RingCSP.Group2.Mps.runO_map_transl, hcorr,
      RingCSP.Group2.Mps.partitionFn_plusShape_eq_sum, RingCSP.Group2.Mps.sum_qOf_eq]
  · set n := (encNats (mpsNats M)).length
    have hTS : 0 < TsqU c (RingCSP.Group2.Mps.plusShape M hp) := by unfold TsqU; positivity
    have hT1 : 1 ≤ ⌈TsqU c (RingCSP.Group2.Mps.plusShape M hp)⌉₊ := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro h0
      rw [Nat.ceil_eq_zero] at h0
      linarith
    have hceil : ⌈TsqU c (RingCSP.Group2.Mps.plusShape M hp)⌉₊ ≤ ⌈T⌉₊ := Nat.ceil_mono hTle
    have hD : 1 ≤ n := by
      have h1 : 1 ≤ (encNat M.p).length := by simp [encNat]
      have h2 : (encNat M.p).length ≤ n := by
        simp only [n, encNats, mpsNats]
        rw [List.flatMap_append, List.flatMap_append, List.length_append,
          List.length_append]
        simp
        omega
      omega
    set X' := ⌈TsqU c (RingCSP.Group2.Mps.plusShape M hp)⌉₊ * (n + 1)
    have hXX : X' ≤ ⌈T⌉₊ * (n + 1) := Nat.mul_le_mul_right _ hceil
    have hX'2 : 2 ≤ X' := by
      have := Nat.mul_le_mul hT1 (show 2 ≤ n + 1 by omega)
      simpa [X'] using this
    have hX : 2 ≤ ⌈T⌉₊ * (n + 1) := le_trans hX'2 hXX
    have hL : n ≤ ⌈T⌉₊ * (n + 1) := by nlinarith
    have hpow : X' ^ e' ≤ (⌈T⌉₊ * (n + 1)) ^ e' := Nat.pow_le_pow_left hXX e'
    have h := hTM _ _ _ _ hrun
    refine Relation.RelatesWithinSteps.mono ?_ h
    simpa [n] using har _ n t Sz hX hL (ht.trans hpow) (hSz.trans hpow)

end RingCSP.Unif
