module

public import RingCSP.Arith.Transl
public import RingCSP.Arith.PosOK
public import RingCSP.Unif.UKSqrt

@[expose] public section

namespace RingCSP.Arith

open RingCSPSpec RingCSPSpecUniform RingCSPSpecArithCircuits RingCSP.Rcsp RingCSP.Unif Groundwork

/-- The time arithmetic (copy of `UKSqrt_arith`). -/
private theorem FIN_arith (C q e' : ℕ) : ∃ e : ℕ, ∀ X L t Sz : ℕ, 2 ≤ X → L ≤ X →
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

private theorem FIN_descLen_pos (S : Shape) : 1 ≤ descLen S := by
  unfold descLen encNats shapeNats
  simp [encNat]
  omega

/-- **`cor:arith-circuits`.** -/
theorem cor_arith_circuits : CorArithCircuits := by
  obtain ⟨c1, hc1⟩ := exists_C1OK
  obtain ⟨cp, htab⟩ := polyT_tab c1
  obtain ⟨x0, c, hc, e', hmain⟩ := emitter_main c1 hc1 cp
  obtain ⟨hP⟩ := UM_isPolyT c1 cp x0 htab
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C, q, hinj, hTM⟩ :=
    RingCSP.Group3.stepped_singleTape (UM c1 cp x0)
  obtain ⟨e, har⟩ := FIN_arith C q e'
  refine ⟨c, hc, Γ, i1, i2, i3, i4, TM, enc, e, fun S => toCirc S (algU c1 x0 S), hinj,
    fun S hS => ?_⟩
  obtain ⟨hlen, t, Sz, ht, hSz, hrun⟩ := hmain S hS
  obtain ⟨hcorr, hleaf⟩ := progU_correct c1 hc1 x0 S hS
  have hTeq : arithBound c S = TsqU c S := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact wellFormed_toCirc S _ (posOK_progU c1 x0 (sdata S))
  · rw [length_toCirc, hTeq]
    simpa [algU] using hlen
  · exact polyOf_toCirc S _ hcorr
  · have hT1 : 1 ≤ ⌈TsqU c S⌉₊ := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro h0
      rw [Nat.ceil_eq_zero] at h0
      have : 0 < TsqU c S := by unfold TsqU; positivity
      linarith
    have hD := FIN_descLen_pos S
    have hX : 2 ≤ ⌈TsqU c S⌉₊ * (descLen S + 1) := by nlinarith
    have hL : descLen S ≤ ⌈TsqU c S⌉₊ * (descLen S + 1) := by nlinarith
    have hR : (UM c1 cp x0).Runs (encNats (shapeNats S)) t Sz
        (encNats (circNats S (toCirc S (algU c1 x0 S)))) := by
      rw [circNats_toCirc]
      unfold UM algU
      rw [progNats_map_toInstr S _ hleaf]
      exact Stepped.mapIn_runs (by rw [decodeShape_enc]; exact hrun)
    have h := hTM _ _ _ _ hR
    rw [hTeq]
    refine Relation.RelatesWithinSteps.mono ?_ h
    have := har _ _ t Sz hX hL ht hSz
    simpa [descLen, TsqU] using this

/-- **`cor:arith-circuits`**, size part. -/
theorem cor_arith_circuits_size : CorArithCircuitsSize := by
  obtain ⟨c, hc, _, _, _, _, _, _, _, _, K, _, h⟩ := cor_arith_circuits
  exact ⟨c, hc, fun S hS => ⟨K S, (h S hS).1, (h S hS).2.1, (h S hS).2.2.1⟩⟩

example : CorArithCircuits := cor_arith_circuits
example : CorArithCircuitsSize := cor_arith_circuits_size

end RingCSP.Arith
