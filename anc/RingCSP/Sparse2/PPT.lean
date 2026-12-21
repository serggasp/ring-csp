module

public import RingCSP.Sparse2.PPDefs
public import RingCSP.Sparse2.LLen
public import RingCSP.Sparse2.PPSplit

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

private theorem PPT_ok_mono (ctx : PCtx) {ρ ρ' : ℕ} (hok : PCtxOK ctx ρ) (h1 : 1 ≤ ρ')
    (h2 : ρ' ≤ ρ) : PCtxOK ctx ρ' := by
  obtain ⟨hI, hd, _, hn, hpad, hP⟩ := hok
  refine ⟨hI, hd, h1, h2.trans hn, le_trans ?_ hpad, hP⟩
  unfold ppPadLen
  have := Nat.mul_le_mul_left ctx.2.2.1 h2
  omega

private theorem PPT_len (ctx : PCtx) (ρ : ℕ) (hok : PCtxOK ctx ρ) (hρ : 2 ≤ ρ) :
    (lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))).length ≤
      16 * (piN ctx.2.1) ^ 4 * 128 ^ (ctx.2.2.1 * (ρ / 2)) := by
  have hlc := PPSplit_ok ctx ρ hok hρ
  have hL := LLen_le _ hlc
  rw [lopListC, List.length_map] at hL
  set lc := ppLc ctx ρ (fieldOf (ppMu ctx ρ))
  have hA : lcA lc = ctx.2.2.1 * (ρ / 2) := rfl
  have hC : lcC lc = ctx.2.2.1 * ((ρ + 1) / 2) := rfl
  have hN : lcN lc = piN ctx.2.1 := rfl
  rw [hA, hC, hN] at hL
  have hd : 1 ≤ ctx.2.2.1 := hok.2.1
  have ha : 1 ≤ ctx.2.2.1 * (ρ / 2) := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  have hca : ctx.2.2.1 * ((ρ + 1) / 2) ≤ 2 * (ctx.2.2.1 * (ρ / 2)) := by
    have : (ρ + 1) / 2 ≤ 2 * (ρ / 2) := by omega
    calc ctx.2.2.1 * ((ρ + 1) / 2) ≤ ctx.2.2.1 * (2 * (ρ / 2)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have haR : (1 : ℝ) ≤ ((ctx.2.2.1 * (ρ / 2) : ℕ) : ℝ) := by exact_mod_cast ha
  have hcaR : ((ctx.2.2.1 * ((ρ + 1) / 2) : ℕ) : ℝ) ≤ 2 * ((ctx.2.2.1 * (ρ / 2) : ℕ) : ℝ) := by
    exact_mod_cast hca
  have he := Real.exp_one_lt_d9
  have hbase : 16 * Real.exp 1 * ((ctx.2.2.1 * ((ρ + 1) / 2) : ℕ) : ℝ) /
      ((ctx.2.2.1 * (ρ / 2) : ℕ) : ℝ) ≤ 128 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith
  have hnn : 0 ≤ 16 * Real.exp 1 * ((ctx.2.2.1 * ((ρ + 1) / 2) : ℕ) : ℝ) /
      ((ctx.2.2.1 * (ρ / 2) : ℕ) : ℝ) := by positivity
  have hpow := pow_le_pow_left₀ hnn hbase (ctx.2.2.1 * (ρ / 2))
  have : ((lopIdxList lc).length : ℝ) ≤
      ((16 * (piN ctx.2.1) ^ 4 * 128 ^ (ctx.2.2.1 * (ρ / 2)) : ℕ) : ℝ) := by
    push_cast
    refine hL.trans ?_
    gcongr
  exact_mod_cast this

private theorem PPT_field (ctx : PCtx) (ρ : ℕ) (hok : PCtxOK ctx ρ) (hρ : 2 ≤ ρ) :
    fieldT (ppMu ctx ρ) ≤ 64 * (piN ctx.2.1) ^ 2 * 16 ^ (ctx.2.2.1 * (ρ / 2)) + 16 := by
  have hlc := PPSplit_ok ctx ρ hok hρ
  obtain ⟨h1, h2⟩ := LLen_Q _ hlc
  rw [h1] at h2
  have h2' : 4 ^ ppMu ctx ρ ≤ 4 * (piN ctx.2.1) ^ 2 * 16 ^ (ctx.2.2.1 * (ρ / 2)) := h2
  rw [fieldT]
  calc 16 * 4 ^ ppMu ctx ρ + 16 ≤ 16 * (4 * (piN ctx.2.1) ^ 2 * 16 ^ (ctx.2.2.1 * (ρ / 2))) + 16 := by
        gcongr
    _ = _ := by ring

private theorem PPT_main (ctx : PCtx) : ∀ (k ρ : ℕ), PCtxOK ctx ρ →
    ppT ctx k ρ ≤ (2 ^ 8 * (piN ctx.2.1 + 2) ^ 4) ^ (Nat.clog 2 ρ) *
      2 ^ (7 * ctx.2.2.1 * ρ) := by
  intro k
  induction k with
  | zero =>
    intro ρ _
    simp only [ppT]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | succ k ih =>
    intro ρ hok
    simp only [ppT]
    split_ifs with hρ1
    · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hρ : 2 ≤ ρ := by omega
    set n := piN ctx.2.1 with hn
    set d := ctx.2.2.1 with hd
    set A := 2 ^ 8 * (n + 2) ^ 4 with hA
    have hok1 := PPT_ok_mono ctx hok (ρ' := (ρ + 1) / 2) (by omega) (by omega)
    have hok2 := PPT_ok_mono ctx hok (ρ' := ρ / 2) (by omega) (by omega)
    have hT1 := ih _ hok1
    have hT2 := ih _ hok2
    set X := A ^ Nat.clog 2 ((ρ + 1) / 2) * 2 ^ (7 * d * ((ρ + 1) / 2)) with hX
    have hT2' : ppT ctx k (ρ / 2) ≤ X := by
      refine hT2.trans ?_
      rw [hX]
      have hApos : 0 < A := by rw [hA]; positivity
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hApos (Nat.clog_mono_right 2 (by omega)))
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega)))
    have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by rw [hX, hA]; positivity)
    have hL := PPT_len ctx ρ hok hρ
    have hF := PPT_field ctx ρ hok hρ
    have hclog : Nat.clog 2 ρ = Nat.clog 2 ((ρ + 1) / 2) + 1 := by
      rw [Nat.clog_of_two_le (by norm_num) hρ]; rfl
    have hexp : 7 * d * ρ = 7 * (d * (ρ / 2)) + 7 * d * ((ρ + 1) / 2) := by
      have : ρ = ρ / 2 + (ρ + 1) / 2 := by omega
      conv_lhs => rw [this]
      ring
    set a := d * (ρ / 2) with ha
    set Ll := (lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))).length
    have h128 : (128 : ℕ) ^ a = 2 ^ (7 * a) := by rw [pow_mul 2 7 a]; norm_num
    have h16 : 16 ^ a ≤ 128 ^ a := Nat.pow_le_pow_left (by norm_num) a
    have hP : 1 ≤ 128 ^ a := Nat.one_le_pow _ _ (by norm_num)
    have hpoly : 96 * n ^ 4 + 64 * n ^ 2 + 20 ≤ A := by
      have e1 : n ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have e2 : n ^ 2 ≤ (n + 2) ^ 4 :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
      have e3 : 1 ≤ (n + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
      rw [hA]; omega
    calc fieldT (ppMu ctx ρ) + Ll * (ppT ctx k ((ρ + 1) / 2) + ppT ctx k (ρ / 2) + 4) + 4
        ≤ (64 * n ^ 2 * 128 ^ a + 16) + 16 * n ^ 4 * 128 ^ a * (X + X + 4 * X) + 4 := by
          gcongr
          · exact hF.trans (by gcongr)
          · omega
      _ = 128 ^ a * (96 * n ^ 4 * X + 64 * n ^ 2) + 20 := by ring
      _ ≤ 128 ^ a * X * (96 * n ^ 4 + 64 * n ^ 2 + 20) := by
          have : 64 * n ^ 2 ≤ 64 * n ^ 2 * X := Nat.le_mul_of_pos_right _ hX1
          have h20 : 20 ≤ 128 ^ a * X * 20 := by nlinarith
          nlinarith
      _ ≤ 128 ^ a * X * A := by gcongr
      _ = A ^ Nat.clog 2 ρ * 2 ^ (7 * d * ρ) := by
          rw [hclog, hexp, hX, h128, pow_succ, pow_add]; ring

theorem PPT_le : ∃ C : ℕ, ∀ (ctx : PCtx) (ρ : ℕ), PCtxOK ctx ρ →
    (ppT ctx ρ ρ : ℝ) ≤
      C * ((piN ctx.2.1 : ℝ) + 2) ^ (C * (1 + Nat.log 2 ρ)) * (2 : ℝ) ^ (C * ctx.2.2.1 * ρ) := by
  refine ⟨12, fun ctx ρ hok => ?_⟩
  have hm := PPT_main ctx ρ ρ hok
  set n := piN ctx.2.1
  set d := ctx.2.2.1
  have hcl : Nat.clog 2 ρ ≤ 1 + Nat.log 2 ρ := by
    apply Nat.clog_le_of_le_pow
    rw [add_comm]
    exact (Nat.lt_pow_succ_log_self (by norm_num) ρ).le
  have hA : 2 ^ 8 * (n + 2) ^ 4 ≤ (n + 2) ^ 12 := by
    have : 2 ^ 8 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    calc 2 ^ 8 * (n + 2) ^ 4 ≤ (n + 2) ^ 8 * (n + 2) ^ 4 := Nat.mul_le_mul_right _ this
      _ = (n + 2) ^ 12 := by ring
  have hN : ppT ctx ρ ρ ≤ 12 * (n + 2) ^ (12 * (1 + Nat.log 2 ρ)) * 2 ^ (12 * d * ρ) := by
    refine hm.trans ?_
    calc (2 ^ 8 * (n + 2) ^ 4) ^ Nat.clog 2 ρ * 2 ^ (7 * d * ρ)
        ≤ ((n + 2) ^ 12) ^ (1 + Nat.log 2 ρ) * 2 ^ (12 * d * ρ) := by
          exact Nat.mul_le_mul ((Nat.pow_le_pow_left hA _).trans
            (Nat.pow_le_pow_right (by positivity) hcl))
            (Nat.pow_le_pow_right (by norm_num)
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))))
      _ ≤ 12 * (n + 2) ^ (12 * (1 + Nat.log 2 ρ)) * 2 ^ (12 * d * ρ) := by
          rw [← pow_mul]
          have : 0 < (n + 2) ^ (12 * (1 + Nat.log 2 ρ)) * 2 ^ (12 * d * ρ) := by positivity
          nlinarith
  have := (Nat.cast_le (α := ℝ)).mpr hN
  push_cast at this
  exact this

end RingCSP.Sparse2
