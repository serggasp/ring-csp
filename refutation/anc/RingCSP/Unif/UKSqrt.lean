module

public import RingCSP.Unif.UKC1
public import RingCSP.Unif.UPMain
public import RingCSP.Unif.UPIsPolyT
public import RingCSP.Unif.UPTabPolyT
public import RingCSP.Unif.UNCorrect
public import RingCSP.Unif.SParse
public import RingCSP.Unif.SInstr
public import RingCSP.Group3.Bridge

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSP.Rcsp Groundwork

/-- The time arithmetic. -/
private theorem UKSqrt_arith (C q e' : ℕ) : ∃ e : ℕ, ∀ X L t Sz : ℕ, 2 ≤ X → L ≤ X →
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

private theorem UKSqrt_descLen_pos (S : Shape) : 1 ≤ descLen S := by
  unfold descLen encNats shapeNats
  simp [encNat]
  omega

/-- **K03.** -/
theorem thmRcspSqrtU : ThmRcspSqrtU := by
  obtain ⟨c1, hc1⟩ := exists_C1OK
  obtain ⟨cp, htab⟩ := polyT_tab c1
  obtain ⟨x0, c, hc, e', hmain⟩ := emitter_main c1 hc1 cp
  obtain ⟨hP⟩ := UM_isPolyT c1 cp x0 htab
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C, q, hinj, hTM⟩ :=
    RingCSP.Group3.stepped_singleTape (UM c1 cp x0)
  obtain ⟨e, har⟩ := UKSqrt_arith C q e'
  refine ⟨c, hc, e, Γ, i1, i2, i3, i4, TM, enc, algU c1 x0, hinj, fun _ S hS _ => ?_⟩
  obtain ⟨hlen, t, Sz, ht, hSz, hrun⟩ := hmain S hS
  obtain ⟨hcorr, hleaf⟩ := progU_correct c1 hc1 x0 S hS
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [algU, TsqU] using hlen
  · exact hcorr
  · have hT1 : 1 ≤ ⌈TsqU c S⌉₊ := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro h0
      rw [Nat.ceil_eq_zero] at h0
      have : 0 < TsqU c S := by unfold TsqU; positivity
      linarith
    have hD := UKSqrt_descLen_pos S
    have hX : 2 ≤ ⌈TsqU c S⌉₊ * (descLen S + 1) := by nlinarith
    have hL : descLen S ≤ ⌈TsqU c S⌉₊ * (descLen S + 1) := by nlinarith
    have hR : (UM c1 cp x0).Runs (encNats (shapeNats S)) t Sz
        (encNats (progNats S (algU c1 x0 S))) := by
      unfold UM algU
      rw [progNats_map_toInstr S _ hleaf]
      exact Stepped.mapIn_runs (by rw [decodeShape_enc]; exact hrun)
    have h := hTM _ _ _ _ hR
    unfold Writes
    refine Relation.RelatesWithinSteps.mono ?_ h
    have := har _ _ t Sz hX hL ht hSz
    simpa [descLen, TsqU] using this

end RingCSP.Unif
