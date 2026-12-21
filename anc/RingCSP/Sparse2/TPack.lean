module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.Sparse2.TMain
public import RingCSP.Sparse2.TValSpec
public import RingCSP.Sparse2.TPrep
public import RingCSP.Sparse2.TSize
public import RingCSP.Sparse2.TPolyT
public import RingCSP.WFree.BridgeW
public import RingCSP.Unif.UKC1
public import RingCSP.Unif.UPTabPolyT

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

/-- The bounds of `TMain_runs` in the form of the bridge `io_bridge_space2`. -/
theorem TPack_bounds (d C CS L W k T S : ℕ) (I : PI)
    (hsz : size (k, I) + piN I ≤ CS * (L + 1) ^ CS) (hW : piW I ≤ W * (L + 1))
    (hT : (T : ℝ) ≤ C * (2 : ℝ) ^ (C * pkRate d k) * ((size (k, I) : ℝ) + piN I + piW I + 2) ^ C)
    (hS : S ≤ C * (size (k, I) + piN I + 2) ^ C) :
    T ≤ C * (CS + 3) ^ C * ⌈(2 : ℝ) ^ (((C : ℝ) + 1) * pkRate d k)⌉₊ * (L + W + 1) ^ ((CS + 2) * C) ∧
      S ≤ C * (CS + 3) ^ C * (L + 1) ^ ((CS + 2) * C) := by
  set R := L + W + 1 with hR
  have hR1 : 1 ≤ R := by omega
  have hRp : ∀ a b, a ≤ b → R ^ a ≤ R ^ b := fun a b h => Nat.pow_le_pow_right hR1 h
  have hL1 : 1 ≤ L + 1 := by omega
  have hB : size (k, I) + piN I + piW I + 2 ≤ (CS + 3) * R ^ (CS + 2) := by
    have h1 : CS * (L + 1) ^ CS ≤ CS * R ^ (CS + 2) :=
      Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) _) (hRp _ _ (by omega)))
    have h2 : W * (L + 1) ≤ R ^ (CS + 2) := by
      calc W * (L + 1) ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
        _ = R ^ 2 := by ring
        _ ≤ _ := hRp _ _ (by omega)
    have h3 : 1 ≤ R ^ (CS + 2) := Nat.one_le_pow _ _ (by omega)
    have e : (CS + 3) * R ^ (CS + 2) = CS * R ^ (CS + 2) + 3 * R ^ (CS + 2) := by ring
    omega
  constructor
  · have hpk := TJRuns_pk_nonneg d k
    have hX : (2 : ℝ) ^ ((C : ℝ) * pkRate d k) ≤ ⌈(2 : ℝ) ^ (((C : ℝ) + 1) * pkRate d k)⌉₊ :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)) (Nat.le_ceil _)
    have hBr : ((size (k, I) : ℝ) + piN I + piW I + 2) ^ C ≤ (((CS + 3) * R ^ (CS + 2) : ℕ) : ℝ) ^ C := by
      apply pow_le_pow_left₀ (by positivity)
      have := (Nat.cast_le (α := ℝ)).2 hB; push_cast at this ⊢; linarith
    have e : (((CS + 3) * R ^ (CS + 2) : ℕ) : ℝ) ^ C = ((CS + 3) ^ C * R ^ ((CS + 2) * C) : ℕ) := by
      push_cast; rw [mul_pow, ← pow_mul, mul_comm (CS + 2) C]
    rw [e] at hBr
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * pkRate d k) := by positivity
    have hfin : (T : ℝ) ≤ ((C * (CS + 3) ^ C * ⌈(2 : ℝ) ^ (((C : ℝ) + 1) * pkRate d k)⌉₊ *
        R ^ ((CS + 2) * C) : ℕ) : ℝ) := by
      calc (T : ℝ) ≤ C * (2 : ℝ) ^ (C * pkRate d k) * ((size (k, I) : ℝ) + piN I + piW I + 2) ^ C := hT
        _ ≤ C * (⌈(2 : ℝ) ^ (((C : ℝ) + 1) * pkRate d k)⌉₊ : ℝ) * (((CS + 3) ^ C * R ^ ((CS + 2) * C) : ℕ) : ℝ) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) hBr (by positivity) (by positivity)
        _ = _ := by push_cast; ring
    exact_mod_cast hfin
  · have hB' : size (k, I) + piN I + 2 ≤ (CS + 3) * (L + 1) ^ (CS + 2) := by
      have h1 : CS * (L + 1) ^ CS ≤ CS * (L + 1) ^ (CS + 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by omega))
      have h3 : 1 ≤ (L + 1) ^ (CS + 2) := Nat.one_le_pow _ _ (by omega)
      have e : (CS + 3) * (L + 1) ^ (CS + 2) = CS * (L + 1) ^ (CS + 2) + 3 * (L + 1) ^ (CS + 2) := by ring
      omega
    calc S ≤ C * (size (k, I) + piN I + 2) ^ C := hS
      _ ≤ C * ((CS + 3) * (L + 1) ^ (CS + 2)) ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB' _)
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm (CS + 2) C, mul_assoc]

theorem TPack_main : ThmPackingPackSpace := by
  intro d hd
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, hx0, C, hrun⟩ := TMain_runs d hd c1 hc1 cp
  obtain ⟨CS, hCS⟩ := TSize_pack d
  obtain ⟨⟨hP⟩, -⟩ := TPolyT_top d c1 cp x0 hx0 htab
  obtain ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, c', e', hinj, hTM⟩ :=
    io_bridge_space2 (tpTopM d c1 cp x0) ((C : ℝ) + 1) (by positivity) (C * (CS + 3) ^ C) ((CS + 2) * C)
  refine ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, c', e', hinj, ?_⟩
  intro I hwf hA
  obtain ⟨hok, -, hlen, -, hwt, hW, hpk, hwe⟩ := TPrep_spec d (by omega) (packT I) hwf hA
  set J := tpInst d (packT I) with hJ
  have hdec := TPrep_dec d I
  rw [← hJ] at hdec
  have hw : ∀ w ∈ piWt J, w ≤ piW J := by
    rw [hwt, hW]; exact hwf.2
  obtain ⟨T, S, hr, hT, hS⟩ := hrun I.k J hok (fun A hA' => (hlen A hA').le) hw
  have hrTop : (tpTopM d c1 cp x0).Runs (encNats I.nats) T S (natWord (tpVal (tcOf d (I.k, J)))) := by
    have h1 : (tpMainM d c1 cp x0).Runs (tpPackIn d (encNats I.nats)) T S (tpVal (tcOf d (I.k, J))) := by
      rw [hdec]; exact hr
    exact Stepped.mapOut_runs (Stepped.mapIn_runs h1)
  have hsz := hCS (encNats I.nats)
  rw [hdec] at hsz
  have hsz' : size (I.k, J) + piN J ≤ CS * ((encNats I.nats).length + 1) ^ CS := by
    simp only at hsz; omega
  have hWJ : piW J ≤ I.W * ((encNats I.nats).length + 1) := by
    rw [hW]; exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨hTb, hSb⟩ := TPack_bounds d C CS (encNats I.nats).length I.W I.k T S J hsz' hWJ hT hS
  have hio := hTM (encNats I.nats) (natWord (tpVal (tcOf d (I.k, J)))) (pkRate d I.k)
    ((encNats I.nats).length + I.W) (encNats I.nats).length T S (TJRuns_pk_nonneg d I.k) le_rfl
    (by omega) hrTop (by simpa [add_assoc, add_comm, add_left_comm] using hTb) hSb
  refine ⟨tpVal (tcOf d (I.k, J)), ?_, ?_⟩
  · have hm := TValSpec_isMax (tcOf d (I.k, J)) (TMain_ok d hd I.k J hok)
    have e1 : (fun F => (toSP (tcI (tcOf d (I.k, J)))).IsPackIn (Finset.Icc 1 (piN (tcI (tcOf d (I.k, J))))) F ∧
        F.card ≤ tcK (tcOf d (I.k, J))) = I.IsPacking := by
      funext F; exact propext (hpk F).symm
    have e2 : (toSP (tcI (tcOf d (I.k, J)))).weight = I.weight := by
      funext F; exact (hwe F).symm
    rw [e1, e2] at hm
    exact hm
  · unfold pkBound
    simpa [add_assoc] using hio

end RingCSP.Sparse2
