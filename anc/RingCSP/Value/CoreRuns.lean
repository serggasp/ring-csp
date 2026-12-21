module

public import RingCSP.Value.SlpRun
public import RingCSP.Value.Sizes
public import RingCSP.Value.CoreValue
public import RingCSP.Unif.UPMain
public import RingCSP.Unif.SParse
public import RingCSP.Value.SdV
public import RingCSP.Value.Parse

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

/-- The halting state of a run. -/
private theorem CoreRuns_reaches_out {α β : Type} {M : Stepped α β} {S t : ℕ} {b : β} {s : M.σ}
    (h : M.Reaches S b s t) : ∃ s' : M.σ, M.out s' = some b ∧ size s' ≤ S := by
  induction h with
  | halt ho hs => exact ⟨_, ho, hs⟩
  | step _ _ _ ih => exact ih

private theorem CoreRuns_encNats_len (l : List ℕ) : (encNats l).length ≤ 2 * size l := by
  induction l with
  | nil => simp [encNats]
  | cons x l ih =>
    have hx : (encNat x).length = 2 * x.size + 1 := by
      simp [encNat, ← Nat.size_eq_bits_len]
      omega
    have e1 : (encNats (x :: l)).length = (encNat x).length + (encNats l).length := by
      simp [encNats]
    rw [size_list] at ih ⊢
    rw [e1, hx]
    simp only [List.map_cons, List.sum_cons, size_nat] at ih ⊢
    omega

private theorem CoreRuns_arith (a a' e' : ℕ) : ∃ e : ℕ, ∀ T N L D t₁ Sz₁ sp lo lP : ℕ,
    1 ≤ T → 1 ≤ L → D ≤ a' * (L + 1) ^ 2 → t₁ ≤ (T * (D + 1)) ^ e' → Sz₁ ≤ (T * (D + 1)) ^ e' →
    sp ≤ a' * (L + 1) ^ 2 → lo ≤ 2 * Sz₁ → lP ≤ T →
    t₁ + 1 + (N + lP) ≤ (T * (N + 1) * (L + 1)) ^ e ∧
      max (sp + Sz₁) (a * (sp + lo + lP + N + 1) ^ 2) + 1 ≤ (T * (N + 1) * (L + 1)) ^ e := by
  set B := (a' + 1) ^ e' with hB
  set K := a' + B + 3 + a * (a' + 2 * B + 3) ^ 2 with hK
  refine ⟨K + (4 * e' + 4), fun T N L D t₁ Sz₁ sp lo lP hT hL hD ht hSz hsp hlo hlP => ?_⟩
  set X := T * (N + 1) * (L + 1) with hX
  have hTX : T ≤ X := by
    rw [hX, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hNX : N + 1 ≤ X := by
    rw [hX, mul_comm T, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hLX : L + 1 ≤ X := by
    rw [hX]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hX2 : 2 ≤ X := by
    have : 2 ≤ L + 1 := by omega
    omega
  set Y := X ^ (2 * e' + 2) with hY
  have hX1 : 1 ≤ X := by omega
  have hXY : X ≤ Y := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ Y := Nat.pow_le_pow_right hX1 (by omega)
  have hX2Y : X ^ 2 ≤ Y := Nat.pow_le_pow_right hX1 (by omega)
  have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ (by omega)
  have hL2 : (L + 1) ^ 2 ≤ Y := (Nat.pow_le_pow_left hLX 2).trans hX2Y
  have hTD : T * (D + 1) ≤ (a' + 1) * X ^ 2 := by
    have h1 : D + 1 ≤ (a' + 1) * (L + 1) ^ 2 := by
      have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h2 : T * (L + 1) ^ 2 ≤ X ^ 2 := by
      have : T * (L + 1) ≤ X := by
        rw [hX, mul_assoc, mul_comm (N + 1), ← mul_assoc]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      calc T * (L + 1) ^ 2 ≤ (T * (L + 1)) ^ 2 := by
            rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) T)
        _ ≤ X ^ 2 := Nat.pow_le_pow_left this 2
    calc T * (D + 1) ≤ T * ((a' + 1) * (L + 1) ^ 2) := Nat.mul_le_mul_left _ h1
      _ = (a' + 1) * (T * (L + 1) ^ 2) := by ring
      _ ≤ (a' + 1) * X ^ 2 := Nat.mul_le_mul_left _ h2
  have hpw : (T * (D + 1)) ^ e' ≤ B * Y := by
    calc (T * (D + 1)) ^ e' ≤ ((a' + 1) * X ^ 2) ^ e' := Nat.pow_le_pow_left hTD _
      _ = B * X ^ (2 * e') := by rw [hB, mul_pow, ← pow_mul]
      _ ≤ B * Y := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
  have ht' : t₁ ≤ B * Y := ht.trans hpw
  have hSz' : Sz₁ ≤ B * Y := hSz.trans hpw
  have hsp' : sp ≤ a' * Y := hsp.trans (Nat.mul_le_mul_left _ hL2)
  have hlP' : lP ≤ Y := hlP.trans (hTX.trans hXY)
  have hN' : N + 1 ≤ Y := hNX.trans hXY
  have hYY : Y ≤ Y * Y := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : sp + lo + lP + N + 1 ≤ (a' + 2 * B + 3) * Y := by nlinarith
  have hS2 : a * (sp + lo + lP + N + 1) ^ 2 ≤ a * (a' + 2 * B + 3) ^ 2 * (Y * Y) := by
    calc a * (sp + lo + lP + N + 1) ^ 2 ≤ a * ((a' + 2 * B + 3) * Y) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS1 2)
      _ = a * (a' + 2 * B + 3) ^ 2 * (Y * Y) := by ring
  have hKY : K * (Y * Y) ≤ X ^ (K + (4 * e' + 4)) := by
    have hK2 : K ≤ X ^ K := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX2 K)
    calc K * (Y * Y) ≤ X ^ K * (Y * Y) := Nat.mul_le_mul_right _ hK2
      _ = X ^ (K + (4 * e' + 4)) := by rw [hY, ← pow_add, ← pow_add]; ring_nf
  have hBY : B * Y ≤ B * (Y * Y) := Nat.mul_le_mul_left _ hYY
  have haY : a' * Y ≤ a' * (Y * Y) := Nat.mul_le_mul_left _ hYY
  have hKe : K * (Y * Y) = a' * (Y * Y) + B * (Y * Y) + 3 * (Y * Y) +
      a * (a' + 2 * B + 3) ^ 2 * (Y * Y) := by rw [hK]; ring
  have hYY1 : 1 ≤ Y * Y := Nat.one_le_iff_ne_zero.mpr (by positivity)
  constructor
  · refine le_trans ?_ hKY
    rw [hKe]
    have : 0 ≤ a * (a' + 2 * B + 3) ^ 2 * (Y * Y) := Nat.zero_le _
    linarith
  · refine le_trans ?_ hKY
    have h1 : sp + Sz₁ + 1 ≤ K * (Y * Y) := by
      rw [hKe]
      have : 0 ≤ a * (a' + 2 * B + 3) ^ 2 * (Y * Y) := Nat.zero_le _
      linarith
    have h2 : a * (sp + lo + lP + N + 1) ^ 2 + 1 ≤ K * (Y * Y) := by
      rw [hKe]
      have : 0 ≤ a' * (Y * Y) + B * (Y * Y) := Nat.zero_le _
      linarith
    have := max_le (Nat.le_sub_of_add_le h1) (Nat.le_sub_of_add_le h2)
    omega

/-- **V15b.** -/
theorem vCore_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ e' : ℕ, ∀ (h : ℕ) (I : VInst), 1 ≤ h → I.WellFormed →
      ∀ p : VPrep, vPrepT (h, toVT I) = .inr p →
      ∃ t Sz : ℕ, t ≤ (vLam c h I * ((vInput h I).length + 1)) ^ e' ∧
        Sz ≤ (vLam c h I * ((vInput h I).length + 1)) ^ e' ∧
        (vCore c1 cp x0).Runs p t Sz (vAns h I) := by
  obtain ⟨x0, c, hc, e', hmain⟩ := emitter_main c1 hc1 cp
  obtain ⟨a, hslp⟩ := slpM_runs
  obtain ⟨a', hsz⟩ := prep_size
  obtain ⟨e, har⟩ := CoreRuns_arith a a' e'
  refine ⟨x0, c, hc, e, fun h I hh hI p hp => ?_⟩
  obtain ⟨-, hR, -, hpe⟩ := vPrepT_inr hp
  have hval : p.sd.Valid := by
    rw [hpe]; exact sdV_valid _ _ _ (toVT_wf I hI) hR
  have hsd : sdata (shapeOfSD p.sd) = p.sd := sdata_shapeOfSD _ hval
  have hred : (shapeOfSD p.sd).Reduced := shapeOfSD_reduced _ hval
  obtain ⟨hlen, t₁, Sz₁, ht₁, hSz₁, hrun⟩ := hmain _ hred
  obtain ⟨-, hleaf⟩ := progU_correct c1 hc1 x0 _ hred
  have hword : vWord p = encNats (shapeNats (shapeOfSD p.sd)) := by
    rw [vWord, shapeNats_sdNats, hsd]
  have hdesc : descLen (shapeOfSD p.sd) = (vWord p).length := by rw [hword]; rfl
  have hM : (Stepped.mapIn vWord (UM c1 cp x0)).Runs p t₁ Sz₁
      (encNats ((progU c1 x0 (sdata (shapeOfSD p.sd))).flatMap onats)) := by
    apply Stepped.mapIn_runs
    unfold UM
    apply Stepped.mapIn_runs
    rw [hword, decodeShape_enc]
    exact hrun
  have hN := hslp p _ _ hsd hleaf
  have hcv := core_value c1 hc1 x0 h I hh hI p hp
  rw [← hsd] at hcv
  rw [hcv] at hN
  have hB := Stepped.bind_runs hM hN
  -- the output length
  obtain ⟨s', hs'o, hs'S⟩ := CoreRuns_reaches_out hrun
  have hout : encNats ((progU c1 x0 (sdata (shapeOfSD p.sd))).flatMap onats) = encNats s'.2.1 := by
    change (if s'.2.2.2.2 then some (encNats s'.2.1) else none) = some _ at hs'o
    split at hs'o
    · exact (Option.some.inj hs'o).symm
    · exact absurd hs'o (by simp)
  have hsz2 : size s'.2.1 ≤ size s' := by
    change size s'.2.1 ≤ size s'.1 + (size s'.2.1 + size s'.2.2)
    omega
  have hlo := CoreRuns_encNats_len s'.2.1
  rw [← hout] at hlo
  -- the bounds
  obtain ⟨hsp, hwl⟩ := hsz h I hI p hp
  have hTpos : 0 < TsqU c (shapeOfSD p.sd) := by unfold TsqU; positivity
  have hT1 : 1 ≤ ⌈TsqU c (shapeOfSD p.sd)⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hTpos).ne'
  have hlP : (progU c1 x0 (sdata (shapeOfSD p.sd))).length ≤ ⌈TsqU c (shapeOfSD p.sd)⌉₊ := by
    exact_mod_cast hlen.trans (Nat.le_ceil _)
  have hL : 1 ≤ (vInput h I).length := by
    simp [vInput, encNats, encNat]
    omega
  rw [hdesc] at ht₁ hSz₁
  obtain ⟨h1, h2⟩ := har _ p.N _ _ t₁ Sz₁ _ _ _ hT1 hL hwl ht₁ hSz₁ hsp (hlo.trans (by omega)) hlP
  rw [vLam_inr hp]
  exact ⟨_, _, h1, h2, hB⟩

end RingCSP.Value
