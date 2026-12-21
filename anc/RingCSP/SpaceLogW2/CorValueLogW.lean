module

public import RingCSP.SpaceLogW2.VLPolyT
public import RingCSP.SpaceLogW2.VLRuns
public import RingCSP.ContSp.CorValueSp

@[expose] public section

namespace RingCSP.SpaceLogW2

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecSpace2 RingCSPSpecSpaceLogW2 RingCSP.Value RingCSP.Unif
  RingCSP.Space2 Groundwork

/-- Space arithmetic: a space `S ≤ (P+1)^{e'}` with `len ≤ P` gives the space
`C (q (len + S + 1)^q + len + 1)` of `stepped_singleTape_space` as `cs (P+1)^{es}`. -/
private theorem CorValueLogW_space_arith (C q e' : ℕ) :
    ∃ cs es : ℕ, ∀ P len S : ℕ, len ≤ P → S ≤ (P + 1) ^ e' →
      C * (q * (len + S + 1) ^ q + len + 1) ≤ cs * (P + 1) ^ es := by
  refine ⟨C * (q * 2 ^ q + 1), (e' + 1) * (q + 1), ?_⟩
  intro P len S hlen hS
  have hY1 : 1 ≤ P + 1 := by omega
  have hYe : P + 1 ≤ (P + 1) ^ (e' + 1) := Nat.le_self_pow (Nat.succ_ne_zero e') (P + 1)
  have hSe : S ≤ (P + 1) ^ (e' + 1) := hS.trans (Nat.pow_le_pow_right hY1 (by omega))
  have hX : len + S + 1 ≤ 2 * (P + 1) ^ (e' + 1) := by omega
  have hXq : (len + S + 1) ^ q ≤ 2 ^ q * (P + 1) ^ ((e' + 1) * q) := by
    calc (len + S + 1) ^ q ≤ (2 * (P + 1) ^ (e' + 1)) ^ q := Nat.pow_le_pow_left hX q
      _ = 2 ^ q * (P + 1) ^ ((e' + 1) * q) := by rw [mul_pow, ← pow_mul]
  have hW : (P + 1) ^ ((e' + 1) * q) ≤ (P + 1) ^ ((e' + 1) * (q + 1)) :=
    Nat.pow_le_pow_right hY1 (Nat.mul_le_mul_left _ (by omega))
  have hlen : len + 1 ≤ (P + 1) ^ ((e' + 1) * (q + 1)) := by
    have h1 : len + 1 ≤ P + 1 := by omega
    have h2 : P + 1 ≤ (P + 1) ^ ((e' + 1) * (q + 1)) :=
      Nat.le_self_pow (Nat.mul_pos (by omega) (by omega)).ne' (P + 1)
    omega
  have hmain : q * (len + S + 1) ^ q + len + 1 ≤
      (q * 2 ^ q + 1) * (P + 1) ^ ((e' + 1) * (q + 1)) := by
    calc q * (len + S + 1) ^ q + len + 1
        ≤ q * (2 ^ q * (P + 1) ^ ((e' + 1) * (q + 1))) + (P + 1) ^ ((e' + 1) * (q + 1)) :=
          by
            rw [add_assoc]
            exact add_le_add (Nat.mul_le_mul_left q (hXq.trans (Nat.mul_le_mul_left _ hW))) hlen
      _ = (q * 2 ^ q + 1) * (P + 1) ^ ((e' + 1) * (q + 1)) := by ring
  calc C * (q * (len + S + 1) ^ q + len + 1)
      ≤ C * ((q * 2 ^ q + 1) * (P + 1) ^ ((e' + 1) * (q + 1))) := Nat.mul_le_mul_left C hmain
    _ = C * (q * 2 ^ q + 1) * (P + 1) ^ ((e' + 1) * (q + 1)) := by ring

/-- **V7.** `cor:value` in space polynomial in the input size. -/
theorem corValueSpaceLogW : CorValueSpaceLogW := by
  obtain ⟨c1, hc1⟩ := exists_C1OK
  obtain ⟨cp, htab⟩ := polyT_tab c1
  obtain ⟨x0, hx0, c, hc, e', hruns⟩ := vlM_runs c1 hc1 cp
  obtain ⟨hP⟩ := vlM_isPolyT c1 cp x0 hx0 htab
  have hPi : IsPolyT (vlM c1 cp x0) := hP
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C, q, hinj, hTM⟩ :=
    stepped_singleTape_space (vlM c1 cp x0)
  obtain ⟨cs, es, hsp⟩ := CorValueLogW_space_arith C q e'
  obtain ⟨c₀, hc₀, har⟩ := RingCSP.Value.final_arith C q e' (c + 1) (by linarith)
  refine ⟨c₀, hc₀, fun r hr d hd => ?_⟩
  obtain ⟨Cl, hCl⟩ := RingCSP.Value.vLam_le c hc r d hr hd
  obtain ⟨c', e, har'⟩ := har Cl
  refine ⟨Γ, i1, i2, i3, i4, TM, enc, c' + cs, max e es, hinj, fun h I hh hI hdom harity => ?_⟩
  obtain ⟨t, Sz, ht, hSz, hrun⟩ := hruns h I hh hI
  obtain ⟨hL1, hL⟩ := hCl h I hh hI hdom harity
  refine ⟨vAns h I, vAns_eq_true h I, ?_⟩
  have hρ0 : 0 ≤ vRate r d h := RingCSP.Value.vRate_nonneg r d h (by omega)
  have hΛX : (vInput h I).length + 1 ≤ vLam c h I * ((vInput h I).length + 1) :=
    Nat.le_mul_of_pos_left _ hL1
  have hSz' : Sz ≤ (vLam c h I * ((vInput h I).length + 1)) ^ e' :=
    hSz.trans (Nat.pow_le_pow_left hΛX e')
  have hL2 : (vLam c h I : ℝ) ≤ Cl * (2 : ℝ) ^ ((c + 1 + 1) * vRate r d h) :=
    hL.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)) (by positivity))
  have key := har' (vLam c h I) (vInput h I).length t Sz (vRate r d h) hρ0 hL1 hL2 ht hSz'
  have hM := hTM _ _ _ _ hrun
  simp only [List.map_cons, List.map_nil] at hM
  refine OutputsWithinTimeSpace.mono hM ?_ ?_
  · unfold RingCSPSpecValue.vBound
    calc _ ≤ c' * ⌈(2 : ℝ) ^ (c₀ * vRate r d h)⌉₊ + c' * ((vInput h I).length + 1) ^ e := key
      _ ≤ (c' + cs) * ⌈(2 : ℝ) ^ (c₀ * vRate r d h)⌉₊
          + (c' + cs) * ((vInput h I).length + 1) ^ max e es :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
            (Nat.mul_le_mul (Nat.le_add_right _ _)
              (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  · have hsp' := hsp (vInput h I).length (vInput h I).length Sz le_rfl hSz
    calc _ ≤ cs * ((vInput h I).length + 1) ^ es := hsp'
      _ ≤ (c' + cs) * ((vInput h I).length + 1) ^ max e es :=
          Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

/-- **V7.** It implies the earlier space statement. -/
theorem impliesValueLogW : ImpliesValueLogW := by
  intro hL
  obtain ⟨c₀, hc₀, hA⟩ := hL
  refine ⟨c₀, hc₀, fun r hr d hd => ?_⟩
  obtain ⟨Γ, i1, i2, i3, i4, M, enc, c, e, hinj, hB⟩ := hA r hr d hd
  refine ⟨Γ, i1, i2, i3, i4, M, enc, c, e, hinj, fun h I hh hI hdom harity => ?_⟩
  obtain ⟨b, hb, hout⟩ := hB h I hh hI hdom harity
  refine ⟨b, hb, OutputsWithinTimeSpace.mono hout le_rfl ?_⟩
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) e)

end RingCSP.SpaceLogW2
