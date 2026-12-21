module

public import RingCSP.UnifSeg.SegDefs
public import RingCSP.Rcsp.PcA4Rank
public import RingCSP.Rcsp.PartHRU
public import RingCSP.A3.PartLowerThm

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

private theorem SRankP_clog_le (R : ℕ) (X : ℝ) (hX : 1 ≤ X) (hRX : (R : ℝ) ≤ X) :
    ((Nat.clog 2 R : ℕ) : ℝ) ≤ Real.logb 2 X + 1 := by
  have hlog0 : 0 ≤ Real.logb 2 X := Real.logb_nonneg (by norm_num) hX
  rcases le_or_gt R 1 with hR | hR
  · rw [Nat.clog_of_right_le_one hR]; push_cast; linarith
  · have hk := Nat.pow_pred_clog_lt_self 2 hR
    have hpos := Nat.clog_pos (by norm_num : 1 < 2) hR
    set k := Nat.clog 2 R with hkdef
    have h1 : ((2 : ℝ) ^ (k.pred : ℕ)) ≤ X := by
      have : ((2 ^ k.pred : ℕ) : ℝ) < R := by exact_mod_cast hk
      push_cast at this; linarith
    have h2 : Real.logb 2 ((2 : ℝ) ^ (k.pred : ℕ)) ≤ Real.logb 2 X :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
    have h3 : (k : ℝ) = (k.pred : ℕ) + 1 := by
      have : k = k.pred + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
      exact_mod_cast this
    linarith

private lemma SRankP_sqrt_sum (a b H : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 4 * H) :
    Real.sqrt a + Real.sqrt b ≤ 2 * (Real.sqrt 2 * Real.sqrt H) := by
  have hH : 0 ≤ H := by linarith
  rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
  have h2H := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * H by positivity)
  have hu := Real.sqrt_nonneg (2 * H)
  have ha' := Real.sq_sqrt ha
  have hb' := Real.sq_sqrt hb
  have hsa := Real.sqrt_nonneg a
  have hsb := Real.sqrt_nonneg b
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

private lemma SRankP_cHR_le : RingCSPSpecA3.cHR ≤ 4 := by
  unfold RingCSPSpecA3.cHR
  have hp := Real.pi_lt_d2
  have hs : Real.sqrt (2 / 3) ≤ 1 := by
    rw [Real.sqrt_le_one]; norm_num
  have := Real.sqrt_nonneg (2 / 3)
  nlinarith [Real.pi_pos]

/-- `c√h ≤ λ log 2 + 2 log(h+1) + 4096 + c` for `h = hch λ`. -/
private lemma SRankP_hbound (lam : ℕ) :
    RingCSPSpecA3.cHR * Real.sqrt (Pc.hch lam) ≤
      lam * Real.log 2 + 2 * Real.log ((Pc.hch lam : ℝ) + 1) + 4096 + RingCSPSpecA3.cHR := by
  have hs := Pc.hch_spec lam
  have hc0 : 0 < RingCSPSpecA3.cHR := by unfold RingCSPSpecA3.cHR; positivity
  have hc4 := SRankP_cHR_le
  set h := Pc.hch lam with hh
  have hlog0 : 0 ≤ Real.log ((h : ℝ) + 1) := Real.log_nonneg (by have : (0:ℝ) ≤ h := Nat.cast_nonneg h; linarith)
  have hlam0 : 0 ≤ (lam : ℝ) * Real.log 2 :=
    mul_nonneg (by positivity) (Real.log_pos (by norm_num)).le
  rcases hs.2.2 with h2 | hlt
  · rw [h2]
    have : Real.sqrt ((2 : ℕ) : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [h2] at hlog0
    nlinarith
  · obtain ⟨m, hm⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    rw [hm] at hlt
    simp only [Nat.add_sub_cancel] at hlt
    have hPL := RingCSP.A3.thm_part_lower m
    have hp1 : (1 : ℝ) ≤ pcount m := by exact_mod_cast one_le_pcount m
    have hlog_lt : Real.log (pcount m) < lam * Real.log 2 := by
      have := Real.log_lt_log (by linarith) hlt
      rwa [Real.log_pow] at this
    have hcard : Real.log (Fintype.card (Nat.Partition m)) = Real.log (pcount m) := rfl
    rw [hcard] at hPL
    have hlogm : Real.log ((m : ℝ) + 2) ≤ Real.log ((h : ℝ) + 1) := by
      refine Real.log_le_log (by positivity) ?_
      rw [hm]; push_cast; linarith
    have hsH : Real.sqrt (h : ℝ) ≤ Real.sqrt m + 1 := by
      rw [hm]; push_cast
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity),
        Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) by positivity),
        Real.sqrt_nonneg ((m : ℝ) + 1), Real.sqrt_nonneg (m : ℝ)]
    have := mul_le_mul_of_nonneg_left hsH hc0.le
    nlinarith

/-- **G00a.** `lem:pieces` (`it:pieces-rank`) in the paper's form: the lower-order term of the rank
bound is `c log₂(2λ)`. -/
theorem pieces_rank_paper : ∃ c : ℕ, ∀ lam : ℕ, 1 ≤ lam → ∀ θ : ℕ, θ < 4 * Pc.hch lam + 1 →
    ((Pc.crP lam θ + Pc.ccP lam θ : ℕ) : ℝ) ≤
      2 * Real.sqrt 2 * lam + c * Real.logb 2 (2 * (lam : ℝ)) := by
  obtain ⟨Ch, hCh⟩ := Pc.hch_le
  have hℓ0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 < RingCSPSpecA3.cHR := by unfold RingCSPSpecA3.cHR; positivity
  have hc4 := SRankP_cHR_le
  have hU : ∀ n : ℕ, Real.log (pcount n) ≤ RingCSPSpecA3.cHR * Real.sqrt n := by
    intro n
    have := hr_upper n
    rwa [show 2 * (n : ℝ) / 3 = (2 / 3) * n by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 / 3 by norm_num), ← mul_assoc] at this
  set A : ℝ := Real.logb 2 (2 * (Ch : ℝ) + 1) with hA
  set B : ℝ := Real.log ((Ch : ℝ) + 1) with hB
  have hA0 : 0 ≤ A := Real.logb_nonneg (by norm_num) (by have : (0:ℝ) ≤ Ch := Nat.cast_nonneg Ch; linarith)
  have hB0 : 0 ≤ B := Real.log_nonneg (by have : (0:ℝ) ≤ Ch := Nat.cast_nonneg Ch; linarith)
  set K : ℝ := 2 * Real.sqrt 2 / Real.log 2 * (2 * B + 4096 + RingCSPSpecA3.cHR) +
    8 * Real.sqrt 2 + 2 * A + 4 + 2 with hK
  refine ⟨⌈K⌉₊, fun lam hl θ hθ => ?_⟩
  have hlam1 : (1 : ℝ) ≤ lam := by exact_mod_cast hl
  set L : ℝ := Real.logb 2 (2 * (lam : ℝ)) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num; linarith
  have hlogL : Real.log (2 * (lam : ℝ)) = Real.log 2 * L := by
    rw [hL, Real.logb, mul_div_cancel₀ _ hℓ0.ne']
  -- the cardinality bridge (as `rank_bound`)
  have hs := Pc.hch_spec lam
  set h := Pc.hch lam with hh
  have hs1 : -(2 * (h : ℤ)) ≤ Pc.sθ lam θ := by unfold Pc.sθ; rw [← hh]; omega
  have hs2 : Pc.sθ lam θ ≤ 2 * (h : ℤ) := by unfold Pc.sθ; rw [← hh]; omega
  have ha : (2 * (h : ℤ) + Pc.sθ lam θ).toNat = θ := by unfold Pc.sθ; rw [← hh]; omega
  have hb : (2 * (h : ℤ) - Pc.sθ lam θ).toNat = 4 * h - θ := by unfold Pc.sθ; rw [← hh]; omega
  have hR := Pc.card_RowIdx_le h (Pc.sθ lam θ) hs1 hs2
  have hC := Pc.card_ColIdx_le h (Pc.sθ lam θ) hs1 hs2
  rw [ha] at hR
  rw [hb] at hC
  have hH0 : (0 : ℝ) < 2 * (h : ℝ) + 1 := by positivity
  have hp : ∀ n : ℕ, (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) * (pcount n : ℝ) := by
    intro n
    have : (1 : ℝ) ≤ (pcount n : ℝ) := by exact_mod_cast one_le_pcount n
    have : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by norm_cast; omega
    nlinarith
  have e1 := SRankP_clog_le _ _ (hp θ) (by exact_mod_cast hR)
  have e2 := SRankP_clog_le _ _ (hp (4 * h - θ)) (by exact_mod_cast hC)
  have hpos : ∀ n : ℕ, (0 : ℝ) < pcount n := fun n => by
    have : (1 : ℝ) ≤ (pcount n : ℝ) := by exact_mod_cast one_le_pcount n
    linarith
  push_cast at e1 e2
  rw [Real.logb_mul hH0.ne' (hpos _).ne'] at e1
  rw [Real.logb_mul hH0.ne' (hpos _).ne'] at e2
  -- the two partition counts
  have hab : (θ : ℝ) + ((4 * h - θ : ℕ) : ℝ) = 4 * (h : ℝ) := by
    have : θ + (4 * h - θ) = 4 * h := by omega
    exact_mod_cast this
  have hsum := SRankP_sqrt_sum _ _ _ (Nat.cast_nonneg θ) (Nat.cast_nonneg _) hab
  have hla : Real.logb 2 (pcount θ) + Real.logb 2 (pcount (4 * h - θ)) ≤
      2 * Real.sqrt 2 / Real.log 2 * (RingCSPSpecA3.cHR * Real.sqrt h) := by
    unfold Real.logb
    rw [← add_div, div_le_iff₀ hℓ0]
    have e : 2 * Real.sqrt 2 / Real.log 2 * (RingCSPSpecA3.cHR * Real.sqrt h) * Real.log 2 =
        2 * (Real.sqrt 2 * Real.sqrt h) * RingCSPSpecA3.cHR := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left hsum hc0.le
    linarith [hU θ, hU (4 * h - θ)]
  have hhb := SRankP_hbound lam
  rw [← hh] at hhb
  -- `h = O(λ²)`
  have hhC : (h : ℝ) ≤ Ch * ((lam : ℝ) + 1) ^ 2 := by
    have h1 : h ≤ Ch * (lam + 1) ^ 2 := hCh lam hl
    have h2 : ((h : ℕ) : ℝ) ≤ ((Ch * (lam + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h1
    push_cast at h2; exact h2
  have hl2 : ((lam : ℝ) + 1) ^ 2 ≤ (2 * (lam : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hl21 : (1 : ℝ) ≤ (2 * (lam : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
  have hCh0 : (0 : ℝ) ≤ Ch := Nat.cast_nonneg Ch
  have hhC' : (h : ℝ) ≤ Ch * (2 * (lam : ℝ)) ^ 2 :=
    hhC.trans (mul_le_mul_of_nonneg_left hl2 hCh0)
  have hlogh : Real.log ((h : ℝ) + 1) ≤ B + 2 * (Real.log 2 * L) := by
    have hle : (h : ℝ) + 1 ≤ ((Ch : ℝ) + 1) * (2 * (lam : ℝ)) ^ 2 := by
      have e : ((Ch : ℝ) + 1) * (2 * (lam : ℝ)) ^ 2 =
          Ch * (2 * (lam : ℝ)) ^ 2 + (2 * (lam : ℝ)) ^ 2 := by ring
      rw [e]; linarith
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hlogL] at this
    rw [hB]; push_cast at this; linarith
  have hlog2h : Real.logb 2 (2 * (h : ℝ) + 1) ≤ A + 2 * L := by
    have hle : 2 * (h : ℝ) + 1 ≤ (2 * (Ch : ℝ) + 1) * (2 * (lam : ℝ)) ^ 2 := by
      have e : (2 * (Ch : ℝ) + 1) * (2 * (lam : ℝ)) ^ 2 =
          2 * (Ch * (2 * (lam : ℝ)) ^ 2) + (2 * (lam : ℝ)) ^ 2 := by ring
      rw [e]; linarith
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hH0 hle
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at this
    rw [hA, hL]; push_cast at this; linarith
  -- assemble
  set q : ℝ := 2 * Real.sqrt 2 / Real.log 2 with hq_def
  have hq : 0 ≤ q := by positivity
  have hX := mul_le_mul_of_nonneg_left hhb hq
  have hY := mul_le_mul_of_nonneg_left hlogh hq
  have hsl : q * ((lam : ℝ) * Real.log 2) = 2 * Real.sqrt 2 * lam := by
    rw [hq_def]; field_simp
  have hsL : q * (Real.log 2 * L) = 2 * Real.sqrt 2 * L := by
    rw [hq_def]; field_simp
  have hKL : (q * (2 * B + 4096 + RingCSPSpecA3.cHR) + 8 * Real.sqrt 2 + 2 * A + 4 + 2) * L ≤
      (⌈K⌉₊ : ℝ) * L := mul_le_mul_of_nonneg_right (Nat.le_ceil K) (by linarith)
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hpart : q * (2 * B + 4096 + RingCSPSpecA3.cHR) ≤
      q * (2 * B + 4096 + RingCSPSpecA3.cHR) * L :=
    le_mul_of_one_le_right (by positivity) hL1
  have hAL := mul_le_mul_of_nonneg_left hL1 hA0
  unfold Pc.crP Pc.ccP
  rw [← hh]
  push_cast
  linarith

end RingCSP.UnifSeg
