module

public import RingCSP.SpaceLogW4.PMCount
public import RingCSP.SpaceLogW4.PMSub
public import RingCSP.SpaceLogW2.KHitting
public import RingCSP.SpaceLogW2.KScale
public import RingCSP.Space4.RSubstRun
public import RingCSP.SpaceLogW.BetaFor

@[expose] public section

namespace RingCSP.SpaceLogW4

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW4
  RingCSPSpecWRate

theorem PMRow_logb_le_sqrt {y : ℝ} (hy : 0 < y) : Real.logb 2 y ≤ 4 * Real.sqrt y := by
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy.le]; ring
  have h2 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hs
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 hl2.le)]

theorem PMRow_logb_le_self {y : ℝ} (hy : 0 < y) : Real.logb 2 y ≤ 2 * y := by
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have h := Real.log_le_sub_one_of_pos hy
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hy.le (sub_nonneg.2 hl2.le)]

theorem PMRow_T {t M : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) :
    (t + 1) * Real.logb 2 (Real.logb 2 (t + 4)) / Real.sqrt (Real.logb 2 (t + 4)) ≤
      16 * ((M + 1) * Real.logb 2 (Real.logb 2 (M + 4)) / Real.sqrt (Real.logb 2 (M + 4))) := by
  have hA2 : 2 ≤ Real.logb 2 (t + 4) := RingCSP.SpaceLogW2.KScale_two_le_logb (by linarith)
  have hB2 : 2 ≤ Real.logb 2 (M + 4) := RingCSP.SpaceLogW2.KScale_two_le_logb (by linarith)
  have hAB : Real.logb 2 (t + 4) ≤ Real.logb 2 (M + 4) :=
    (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).2 (by linarith)
  have hL1B : 1 ≤ Real.logb 2 (Real.logb 2 (M + 4)) :=
    RingCSP.SpaceLogW2.KScale_one_le_logb hB2
  have hA1 : 1 ≤ Real.logb 2 (t + 4) := RingCSP.SpaceLogW2.KScale_one_le_logb (by linarith)
  have hL1A : 0 ≤ Real.logb 2 (Real.logb 2 (t + 4)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hApos : 0 < Real.logb 2 (t + 4) := by linarith
  have hBpos : 0 < Real.logb 2 (M + 4) := by linarith
  set A := Real.logb 2 (t + 4) with hAdef
  set B := Real.logb 2 (M + 4) with hBdef
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hApos
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 hBpos
  rcases le_total (M + 4) ((t + 4) ^ 2) with hc | hc
  · -- case 1: `B ≤ 2A`
    have hBA : B ≤ 2 * A := by
      have h1 : Real.logb 2 (M + 4) ≤ Real.logb 2 ((t + 4) ^ 2) :=
        (Real.logb_le_logb (by norm_num) (by linarith) (pow_pos (by linarith) 2)).2 hc
      have h2 : Real.logb 2 ((t + 4) ^ 2) = 2 * A := by
        rw [sq, Real.logb_mul (by linarith) (by linarith)]; ring
      linarith
    have hba : Real.sqrt B ≤ 2 * Real.sqrt A := by
      nlinarith [Real.sq_sqrt hApos.le, Real.sq_sqrt hBpos.le, Real.sqrt_nonneg A, Real.sqrt_nonneg B]
    have h1 : Real.logb 2 A ≤ Real.logb 2 B :=
      (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).2 hAB
    have h2 : Real.logb 2 A / Real.sqrt A ≤ 2 * Real.logb 2 B / Real.sqrt B := by
      rw [div_le_div_iff₀ hsA hsB]
      nlinarith [mul_le_mul_of_nonneg_right h1 hsB.le,
        mul_nonneg (by linarith : (0:ℝ) ≤ Real.logb 2 B) (by linarith : (0:ℝ) ≤ 2 * Real.sqrt A - Real.sqrt B)]
    have h3 : (t + 1) * (Real.logb 2 A / Real.sqrt A) ≤ (M + 1) * (2 * Real.logb 2 B / Real.sqrt B) :=
      mul_le_mul (by linarith) h2 (div_nonneg hL1A hsA.le) (by linarith)
    have h4 : 0 ≤ (M + 1) * Real.logb 2 B / Real.sqrt B :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hsB.le
    have e1 : (t + 1) * Real.logb 2 A / Real.sqrt A = (t + 1) * (Real.logb 2 A / Real.sqrt A) := by ring
    have e2 : (M + 1) * (2 * Real.logb 2 B / Real.sqrt B) = 2 * ((M + 1) * Real.logb 2 B / Real.sqrt B) := by ring
    have e3 : (M + 1) * Real.logb 2 B / Real.sqrt B = (M + 1) * Real.logb 2 B / Real.sqrt B := rfl
    rw [e1]
    linarith
  · -- case 2: `(t+4)^2 ≤ M+4`
    have hlogA : Real.logb 2 A / Real.sqrt A ≤ 4 := by
      rw [div_le_iff₀ hsA]
      have := PMRow_logb_le_sqrt (y := A) hApos
      linarith
    have hBB : B ≤ 2 * (M + 4) := PMRow_logb_le_self (by linarith)
    have hbsq : Real.sqrt B ^ 2 ≤ 2 * (M + 4) := by rw [Real.sq_sqrt hBpos.le]; exact hBB
    have hM : 12 ≤ M := by nlinarith
    have hta : (t + 1) ^ 2 ≤ M + 4 := by nlinarith
    have key : ((t + 1) * Real.sqrt B) ^ 2 ≤ (4 * (M + 1)) ^ 2 := by
      rw [mul_pow]
      calc (t + 1) ^ 2 * Real.sqrt B ^ 2 ≤ (M + 4) * (2 * (M + 4)) :=
            mul_le_mul hta hbsq (sq_nonneg _) (by linarith)
        _ ≤ (4 * (M + 1)) ^ 2 := by nlinarith
    have key2 : (t + 1) * Real.sqrt B ≤ 4 * (M + 1) := by
      nlinarith [key, mul_nonneg (by linarith : (0:ℝ) ≤ t + 1) hsB.le]
    have hq : 1 / Real.sqrt B ≤ Real.logb 2 B / Real.sqrt B :=
      div_le_div_of_nonneg_right hL1B hsB.le
    have h5 : (t + 1) * (Real.logb 2 A / Real.sqrt A) ≤ (t + 1) * 4 :=
      mul_le_mul_of_nonneg_left hlogA (by linarith)
    have h7 : 4 * (t + 1) ≤ 16 * (M + 1) / Real.sqrt B := by
      rw [le_div_iff₀ hsB]; nlinarith [key2]
    have h8 : 16 * (M + 1) / Real.sqrt B = 16 * ((M + 1) * (1 / Real.sqrt B)) := by ring
    have h9 : (M + 1) * (1 / Real.sqrt B) ≤ (M + 1) * (Real.logb 2 B / Real.sqrt B) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    have e1 : (t + 1) * Real.logb 2 A / Real.sqrt A = (t + 1) * (Real.logb 2 A / Real.sqrt A) := by ring
    have e3 : (M + 1) * Real.logb 2 B / Real.sqrt B = (M + 1) * (Real.logb 2 B / Real.sqrt B) := by ring
    rw [e1, e3]
    linarith

/-- Monotonicity of `linBound` in `n` (up to the constant `16`). -/
theorem PMRow_linBound_mono_n {c : ℝ} (hc : 0 ≤ c) {m M : ℕ} (hmM : m ≤ M) (W : ℕ) :
    linBound c m 1 W ≤ linBound (16 * c) M 1 W := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hmM' : (m:ℝ) ≤ M := by exact_mod_cast hmM
  have hW : (0:ℝ) ≤ W := Nat.cast_nonneg W
  have hbase : (m:ℝ) * W + 2 ≤ (M:ℝ) * W + 2 := by nlinarith
  have hbase1 : (1:ℝ) ≤ (M:ℝ) * W + 2 := by nlinarith
  have hexp1 : c * ((m:ℝ) + 1) * Real.logb 2 (Real.logb 2 ((m:ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((m:ℝ) + 4)) ≤
      16 * c * ((M:ℝ) + 1) * Real.logb 2 (Real.logb 2 ((M:ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((M:ℝ) + 4)) := by
    have key := PMRow_T hm0 hmM'
    have e1 : c * ((m:ℝ) + 1) * Real.logb 2 (Real.logb 2 ((m:ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((m:ℝ) + 4)) =
        c * (((m:ℝ) + 1) * Real.logb 2 (Real.logb 2 ((m:ℝ) + 4)) /
          Real.sqrt (Real.logb 2 ((m:ℝ) + 4))) := by ring
    have e2 : 16 * c * ((M:ℝ) + 1) * Real.logb 2 (Real.logb 2 ((M:ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((M:ℝ) + 4)) =
        c * (16 * (((M:ℝ) + 1) * Real.logb 2 (Real.logb 2 ((M:ℝ) + 4)) /
          Real.sqrt (Real.logb 2 ((M:ℝ) + 4)))) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left key hc
  simp only [linBound, Nat.cast_one, mul_one]
  apply mul_le_mul
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1
  · calc ((m:ℝ) * W + 2) ^ c ≤ ((M:ℝ) * W + 2) ^ c :=
          Real.rpow_le_rpow (by positivity) hbase hc
      _ ≤ ((M:ℝ) * W + 2) ^ (16 * c) :=
          Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)
  · positivity
  · positivity

/-- `logb 2 (x + 2) ≥ 0` for `x ≥ 0`. -/
theorem PMRow_logb_nn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.logb 2 (x + 2) :=
  Real.logb_nonneg (by norm_num) (by linarith)

theorem PMRow_logSpace_one (c : ℝ) (n W : ℕ) :
    logSpace c n 1 W = c * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c := by
  unfold logSpace
  simp

/-- Time of the substituted program: the zero prefix, the query programs and the source. -/
theorem PMRow_cost_sub {Q' Q : Type} (σ : Q' → RingCSP.Space2.RP Q) (P : List (RInstr Q')) (ν β : ℕ)
    (hσ : ∀ q r, rBitCost ((gBits ν β + 1) ^ 2) (gBits ν β + 1) (σ q r) ≤ 1 * (gBits ν β + 1)) :
    gCost ν β (RingCSP.Space2.rSubstAt σ P 0) ≤
      gSpace ν β P + (gBits ν β + 1) + 3 * gCost ν β P := by
  have h := RingCSP.Space4.rBitCost_rSubstAt_le σ P ((gBits ν β + 1) ^ 2) (gBits ν β + 1) 1 hσ
  unfold gCost gSpace
  have e : (rNumRegs P + 1) * (gBits ν β + 1) = (gBits ν β + 1) * rNumRegs P + (gBits ν β + 1) := by
    ring
  nlinarith

/-- Space of the substituted program: at most two registers more than the source. -/
theorem PMRow_space_sub {Q' Q : Type} (σ : Q' → RingCSP.Space2.RP Q) (P : List (RInstr Q')) (ν β : ℕ)
    (hσR : ∀ q, RingCSP.Space2.RRegsIn (σ q) 1) :
    gSpace ν β (RingCSP.Space2.rSubstAt σ P 0) ≤ gSpace ν β P + 2 * (gBits ν β + 1) := by
  have h := RingCSP.Space4.rNumRegs_rSubstAt_le σ P 1 hσR le_rfl
  unfold gSpace
  calc (gBits ν β + 1) * rNumRegs (RingCSP.Space2.rSubstAt σ P 0)
      ≤ (gBits ν β + 1) * (rNumRegs P + 1 + 1) := Nat.mul_le_mul_left _ h
    _ = (gBits ν β + 1) * rNumRegs P + 2 * (gBits ν β + 1) := by ring

/-- A lower bound of `linBound` by its base power. -/
theorem PMRow_lin_ge {c : ℝ} (hc : 0 ≤ c) (n W : ℕ) :
    ((n : ℝ) * W + 2) ^ c ≤ linBound c n 1 W := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL1 : 1 ≤ Real.logb 2 ((n : ℝ) + 4) :=
    RingCSP.SpaceLogW2.KScale_one_le_logb (by linarith)
  have hL : 0 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hx : 0 ≤ c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) :=
    div_nonneg (mul_nonneg (mul_nonneg hc (by linarith)) hL) (Real.sqrt_nonneg _)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) := Real.one_le_rpow (by norm_num) hx
  unfold linBound
  simp only [Nat.cast_one, mul_one]
  exact le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) h1

/-- Four times `linBound` at `c` is at most `linBound` at `c + 2`. -/
theorem PMRow_four_le {c : ℝ} (_hc : 0 ≤ c) (n W : ℕ) :
    4 * linBound c n 1 W ≤ linBound (c + 2) n 1 W := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hM : (2 : ℝ) ≤ (n : ℝ) * W + 2 := by nlinarith
  have hL1 : 1 ≤ Real.logb 2 ((n : ℝ) + 4) :=
    RingCSP.SpaceLogW2.KScale_one_le_logb (by linarith)
  have hL : 0 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hS : 0 ≤ Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := Real.sqrt_nonneg _
  have hE : c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) ≤
      (c + 2) * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := by
    apply div_le_div_of_nonneg_right _ hS
    apply mul_le_mul_of_nonneg_right _ hL
    nlinarith
  have h2 : (2 : ℝ) ^ (c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) ≤
      (2 : ℝ) ^ ((c + 2) * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hE
  have hM2 : (4 : ℝ) ≤ ((n : ℝ) * W + 2) ^ 2 := by nlinarith
  have hpow : ((n : ℝ) * W + 2) ^ (c + 2) = ((n : ℝ) * W + 2) ^ c * ((n : ℝ) * W + 2) ^ 2 := by
    rw [Real.rpow_add (by linarith), Real.rpow_two]
  unfold linBound
  simp only [Nat.cast_one, mul_one]
  rw [hpow]
  have ha0 : (0 : ℝ) ≤ (2 : ℝ) ^ (c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) := Real.rpow_nonneg (by norm_num) _
  have hb0 : (0 : ℝ) ≤ ((n : ℝ) * W + 2) ^ c := Real.rpow_nonneg (by linarith) _
  have k1 := mul_le_mul_of_nonneg_right hM2 (mul_nonneg ha0 hb0)
  have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hb0)
    (by linarith : (0 : ℝ) ≤ ((n : ℝ) * W + 2) ^ 2)
  nlinarith

/-- Real bounds on the logarithmic quantities of the instance (with `N ≤ q n`). -/
theorem PMRow_bounds (q n N W : ℕ) (hq : 1 ≤ q) (hW : 1 ≤ W) (hN : N ≤ q * n) :
    (N : ℝ) + Real.logb 2 ((N : ℝ) * W + 2) + 2 ≤
        ((q : ℝ) + Real.logb 2 (q : ℝ) + 1) * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ∧
      ((N : ℝ) + 1) * ((betaFor 1 (N * W) : ℕ) : ℝ) + 1 ≤
        ((q : ℝ) * (Real.logb 2 (q : ℝ) + 1) + 1) * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ 2 ∧
      1 ≤ (n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2 ∧
      (n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2 ≤ ((n : ℝ) * W + 2) ^ 3 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hNq : (N : ℝ) ≤ q * n := by exact_mod_cast hN
  have hM : (2 : ℝ) ≤ (n : ℝ) * W + 2 := by nlinarith
  have hLq : 0 ≤ Real.logb 2 (q : ℝ) := Real.logb_nonneg (by norm_num) hq'
  have hL : 0 ≤ Real.logb 2 ((n : ℝ) * W + 2) := Real.logb_nonneg (by norm_num) (by linarith)
  have hLN : Real.logb 2 ((N : ℝ) * W + 2) ≤
      Real.logb 2 (q : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) := by
    rw [← Real.logb_mul (by linarith : (0 : ℝ) < q).ne' (by linarith : (0 : ℝ) < (n : ℝ) * W + 2).ne']
    apply (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right hNq (by linarith : (0 : ℝ) ≤ W)]
  have hβ : ((betaFor 1 (N * W) : ℕ) : ℝ) ≤ Real.logb 2 ((N : ℝ) * W + 2) + 2 := by
    have h := RingCSP.SpaceLogW.betaFor_le_real 1 (N * W)
    push_cast at h
    linarith
  have hβ' : ((betaFor 1 (N * W) : ℕ) : ℝ) ≤
      Real.logb 2 (q : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2 := by linarith
  have hB1 : 1 ≤ (n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2 := by linarith
  have hNB : (N : ℝ) + 1 ≤ q * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) := by
    nlinarith [mul_nonneg hLq hn, mul_nonneg hLq hL]
  have hβB : ((betaFor 1 (N * W) : ℕ) : ℝ) ≤
      (Real.logb 2 (q : ℝ) + 1) * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) := by
    nlinarith [mul_nonneg hLq hn, mul_nonneg hLq hL, mul_nonneg hn hL]
  have hβ0 : (0 : ℝ) ≤ ((betaFor 1 (N * W) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hqB0 : (0 : ℝ) ≤ q * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) := by
    have : (0 : ℝ) ≤ q := by linarith
    positivity
  have hprod := mul_le_mul hNB hβB hβ0 hqB0
  have hB2 : 1 ≤ ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ 2 := one_le_pow₀ hB1
  have hLM : Real.logb 2 ((n : ℝ) * W + 2) ≤ 2 * ((n : ℝ) * W + 2) :=
    PMRow_logb_le_self (by linarith)
  have hnM : (n : ℝ) ≤ (n : ℝ) * W + 2 := by nlinarith
  have hM4 : (4 : ℝ) ≤ ((n : ℝ) * W + 2) ^ 2 := by nlinarith
  have hM3 : 4 * ((n : ℝ) * W + 2) ≤ ((n : ℝ) * W + 2) ^ 3 := by
    have e3 : ((n : ℝ) * W + 2) ^ 3 = ((n : ℝ) * W + 2) * ((n : ℝ) * W + 2) ^ 2 := by ring
    rw [e3]
    nlinarith [mul_le_mul_of_nonneg_left hM4 (by linarith : (0 : ℝ) ≤ (n : ℝ) * W + 2)]
  refine ⟨?_, ?_, hB1, ?_⟩
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q) hL, mul_nonneg hLq hn, mul_nonneg hLq hL]
  · nlinarith [hprod, hB2]
  · linarith

theorem tabKPartialMaxSatLogW : TabKPartialMaxSatLogW := by
  unfold TabKPartialMaxSatLogW
  intro k A hk hA
  obtain ⟨c₀, hc₀, Am, hAm⟩ := RingCSP.SpaceLogW2.tabKMinOnesLogW (k + 1) (by omega)
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = A + 1 := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by omega
  have hqR1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  obtain ⟨C, hC1, hCscale⟩ := RingCSP.SpaceLogW2.linBound_scale q hq1
  have hLq : 0 ≤ Real.logb 2 (q : ℝ) := Real.logb_nonneg (by norm_num) hqR1
  obtain ⟨L₀, hL₀⟩ : ∃ x : ℝ, x = c₀ * ((q : ℝ) + Real.logb 2 (q : ℝ) + 1) ^ c₀ := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ x : ℝ, x = (q : ℝ) * (Real.logb 2 (q : ℝ) + 1) + 1 := ⟨_, rfl⟩
  have hL₀nn : 0 ≤ L₀ := by
    rw [hL₀]; exact mul_nonneg hc₀.le (Real.rpow_nonneg (by linarith) _)
  have hK1nn : 0 ≤ K1 := by
    rw [hK1]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q) hLq]
  obtain ⟨c₁, hc₁⟩ : ∃ x : ℝ, x = max 2 c₀ := ⟨_, rfl⟩
  have hc₁2 : 2 ≤ c₁ := by rw [hc₁]; exact le_max_left _ _
  have hc₁c : c₀ ≤ c₁ := by rw [hc₁]; exact le_max_right _ _
  obtain ⟨D₂, hD₂⟩ : ∃ x : ℝ, x = L₀ + 2 * K1 := ⟨_, rfl⟩
  have hD₂nn : 0 ≤ D₂ := by rw [hD₂]; linarith
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt ((A : ℝ) * (L₀ + K1)) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨p, hp⟩ : ∃ x : ℝ, x = (t : ℝ) + (1 + 3 * c₁) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ x : ℝ, x = C * (16 * c₀) := ⟨_, rfl⟩
  obtain ⟨cT, hcT⟩ : ∃ x : ℝ, x = max c₂ p := ⟨_, rfl⟩
  obtain ⟨cS, hcS⟩ : ∃ x : ℝ, x = max c₁ D₂ := ⟨_, rfl⟩
  obtain ⟨cF, hcF⟩ : ∃ x : ℝ, x = max (cT + 2) cS := ⟨_, rfl⟩
  have hc₂nn : 0 ≤ c₂ := by rw [hc₂]; exact mul_nonneg (by linarith) (by linarith)
  have hpnn : 0 ≤ p := by
    rw [hp]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have hcT0 : 0 ≤ cT := by rw [hcT]; exact le_trans hc₂nn (le_max_left _ _)
  have hcTc₂ : c₂ ≤ cT := by rw [hcT]; exact le_max_left _ _
  have hcTp : p ≤ cT := by rw [hcT]; exact le_max_right _ _
  have hcS1 : c₁ ≤ cS := by rw [hcS]; exact le_max_left _ _
  have hcSD : D₂ ≤ cS := by rw [hcS]; exact le_max_right _ _
  have hcF1 : cT + 2 ≤ cF := by rw [hcF]; exact le_max_left _ _
  have hcFS : cS ≤ cF := by rw [hcF]; exact le_max_right _ _
  refine ⟨cF, by linarith, fun n s W H sc tab a => RingCSP.Space2.rSubstAt (pmSub W) (Am (n + s) W (pmClauses H sc tab) a) 0, ?_⟩
  intro n s W H sc tab hW hH hne hsc hsum
  dsimp only
  -- basic bounds on the instance
  have hs : s ≤ A * n := by
    calc s = ∑ _j : Fin s, 1 := by simp
      _ ≤ ∑ j, (sc j).length := Finset.sum_le_sum (fun j _ => List.length_pos_of_ne_nil (hne j))
      _ ≤ A * n := hsum
  have hsR : (s : ℝ) ≤ A * n := by exact_mod_cast hs
  have hNqn : n + s ≤ q * n := by rw [hq]; nlinarith
  have hNqn' : n + s ≤ n * q := by rw [Nat.mul_comm]; exact hNqn
  have hsW : s * W + 1 ≤ A * (n * W + 2) := by
    have := Nat.mul_le_mul_right W hs; nlinarith
  have hsWR : (s : ℝ) * W + 1 ≤ (A : ℝ) * ((n : ℝ) * W + 2) := by exact_mod_cast hsW
  have hsWN : s * W ≤ (n + s) * W := Nat.mul_le_mul_right W (Nat.le_add_left s n)
  have hM0 : (0 : ℝ) < (n : ℝ) * W + 2 := by positivity
  have hM2 : (2 : ℝ) ≤ (n : ℝ) * W + 2 := by
    have : (0 : ℝ) ≤ n * W := by positivity
    linarith
  obtain ⟨hcorrM, htimeM, hspaceM⟩ :=
    hAm (n + s) W (pmClauses H sc tab) hW (pm_width k H sc tab hH hsc)
  -- the numerical bounds
  obtain ⟨hb1, hb2, hb3, hb4⟩ := PMRow_bounds q n (n + s) W hq1 hW hNqn
  rw [← hK1] at hb2
  have hβR : (gBits (n + s + 1) (betaFor 1 ((n + s) * W)) : ℝ) + 1 =
      (((n + s : ℕ) : ℝ) + 1) * ((betaFor 1 ((n + s) * W) : ℕ) : ℝ) + 1 := by
    unfold gBits; push_cast; ring
  -- LS = logSpace c₀ (n+s) 1 W is at most `L₀ B^{c₁}`
  have hB1 : 1 ≤ (n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2 := hb3
  have hLS : logSpace c₀ (n + s) 1 W ≤ L₀ * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁ := by
    rw [PMRow_logSpace_one, hL₀]
    have hLN0 : 0 ≤ Real.logb 2 (((n + s : ℕ) : ℝ) * W + 2) :=
      PMRow_logb_nn _ (by positivity)
    have hBN0 : 0 ≤ ((n + s : ℕ) : ℝ) + Real.logb 2 (((n + s : ℕ) : ℝ) * W + 2) + 2 := by
      have : (0 : ℝ) ≤ ((n + s : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hqpos : (0 : ℝ) ≤ (q : ℝ) + Real.logb 2 (q : ℝ) + 1 := by linarith
    calc c₀ * (((n + s : ℕ) : ℝ) + Real.logb 2 (((n + s : ℕ) : ℝ) * W + 2) + 2) ^ c₀
        ≤ c₀ * (((q : ℝ) + Real.logb 2 (q : ℝ) + 1) *
            ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2)) ^ c₀ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hBN0 hb1 hc₀.le) hc₀.le
      _ = c₀ * (((q : ℝ) + Real.logb 2 (q : ℝ) + 1) ^ c₀ *
            ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₀) := by
          rw [Real.mul_rpow hqpos (by linarith)]
      _ ≤ c₀ * (((q : ℝ) + Real.logb 2 (q : ℝ) + 1) ^ c₀ *
            ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hB1 hc₁c) (Real.rpow_nonneg hqpos _)) hc₀.le
      _ = _ := by ring
  -- the squared bound on the sum of queries
  have hB2c : ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ 2 ≤
      ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num; linarith)
  have hQ : ((gBits (n + s + 1) (betaFor 1 ((n + s) * W)) : ℝ) + 1) ≤
      K1 * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁ := by
    rw [hβR]
    have hK1B : K1 * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ 2 ≤
        K1 * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁ :=
      mul_le_mul_of_nonneg_left hB2c hK1nn
    linarith
  -- the B-power bound in terms of M = n W + 2
  have hB3 : ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁ ≤
      ((n : ℝ) * W + 2) ^ (3 * c₁) := by
    calc ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁
        ≤ (((n : ℝ) * W + 2) ^ 3) ^ c₁ :=
          Real.rpow_le_rpow (by linarith) hb4 (by linarith)
      _ = ((n : ℝ) * W + 2) ^ (3 * c₁) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
  have hBN0 : 0 ≤ ((n + s : ℕ) : ℝ) + Real.logb 2 (((n + s : ℕ) : ℝ) * W + 2) + 2 := by
    have : (0 : ℝ) ≤ ((n + s : ℕ) : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ Real.logb 2 (((n + s : ℕ) : ℝ) * W + 2) :=
      PMRow_logb_nn _ (by positivity)
    linarith
  have hLS0 : 0 ≤ logSpace c₀ (n + s) 1 W := by
    rw [PMRow_logSpace_one]
    exact mul_nonneg hc₀.le (Real.rpow_nonneg hBN0 _)
  have hQ0 : 0 ≤ ((gBits (n + s + 1) (betaFor 1 ((n + s) * W)) : ℝ) + 1) := by positivity
  -- the polynomial bound for the time: (s W + 1) (LS + Q) ≤ M^p
  have hX : ((s : ℝ) * W + 1) * (logSpace c₀ (n + s) 1 W +
      ((gBits (n + s + 1) (betaFor 1 ((n + s) * W)) : ℝ) + 1)) ≤ ((n : ℝ) * W + 2) ^ p := by
    have hLQ : logSpace c₀ (n + s) 1 W +
        ((gBits (n + s + 1) (betaFor 1 ((n + s) * W)) : ℝ) + 1) ≤
        (L₀ + K1) * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁ := by
      have e : (L₀ + K1) * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁ =
          L₀ * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁ +
            K1 * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁ := by ring
      rw [e]; linarith
    have hAM0 : (0 : ℝ) ≤ (A : ℝ) * ((n : ℝ) * W + 2) := by positivity
    have hLK0 : 0 ≤ L₀ + K1 := by linarith
    calc ((s : ℝ) * W + 1) * (logSpace c₀ (n + s) 1 W +
          ((gBits (n + s + 1) (betaFor 1 ((n + s) * W)) : ℝ) + 1))
        ≤ ((A : ℝ) * ((n : ℝ) * W + 2)) * ((L₀ + K1) * ((n : ℝ) * W + 2) ^ (3 * c₁)) := by
          apply mul_le_mul hsWR
          · exact le_trans hLQ (mul_le_mul_of_nonneg_left hB3 hLK0)
          · exact add_nonneg hLS0 hQ0
          · exact hAM0
      _ = ((A : ℝ) * (L₀ + K1)) * ((n : ℝ) * W + 2) ^ (1 + 3 * c₁) := by
          rw [Real.rpow_add hM0, Real.rpow_one]; ring
      _ ≤ (2 : ℝ) ^ t * ((n : ℝ) * W + 2) ^ (1 + 3 * c₁) :=
          mul_le_mul_of_nonneg_right ht.le (Real.rpow_nonneg hM0.le _)
      _ ≤ ((n : ℝ) * W + 2) ^ t * ((n : ℝ) * W + 2) ^ (1 + 3 * c₁) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hM2 t) (Real.rpow_nonneg hM0.le _)
      _ = ((n : ℝ) * W + 2) ^ p := by
          rw [hp, ← Real.rpow_natCast, ← Real.rpow_add hM0]
  have hMZ : ((n : ℝ) * W + 2) ^ p ≤ linBound cT n 1 W :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hcTp) (PMRow_lin_ge hcT0 n W)
  have hY : linBound c₀ (n + s) 1 W ≤ linBound c₂ n 1 W := by
    have h1 := PMRow_linBound_mono_n hc₀.le hNqn' W
    have h2 := hCscale (16 * c₀) (by linarith) n W
    rw [← hc₂] at h2
    exact le_trans h1 h2
  have hY' : linBound c₂ n 1 W ≤ linBound cT n 1 W := RingCSP.SpaceLogW2.linBound_mono_c hcTc₂ n 1 W
  have hfour := PMRow_four_le hcT0 n W
  have hfin : linBound (cT + 2) n 1 W ≤ linBound cF n 1 W :=
    RingCSP.SpaceLogW2.linBound_mono_c hcF1 n 1 W
  have hcast : ((s * W + 1 : ℕ) : ℝ) = (s : ℝ) * W + 1 := by push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · -- correctness
    intro wt f hf a ha
    obtain ⟨u, hu1, hu2⟩ := hcorrM (pmWt wt) f hf a (le_trans ha hsWN)
    refine ⟨u, ?_, ?_⟩
    · rw [hu1, RingCSP.Space4.rSubstAt_run (pmSub W) (Am (n + s) W (pmClauses H sc tab) a) 1
        (fun q => pm_sub_regs W q)
        (kOracleG wt (n + s + 1) (betaFor 1 ((n + s) * W)) f)
        (kOracleG (pmWt wt) (n + s + 1) (betaFor 1 ((n + s) * W)) f)
        (fun q r regs => pm_sub_run wt (n + s + 1) (betaFor 1 ((n + s) * W)) f q r regs) 0
        (Nat.zero_le _)]
    · rw [hu2]; exact pm_count H sc tab wt a
  · -- time
    have hcost : ∀ a ∈ Finset.range (s * W + 1),
        ((gCost (n + s + 1) (betaFor 1 ((n + s) * W))
          (RingCSP.Space2.rSubstAt (pmSub W) (Am (n + s) W (pmClauses H sc tab) a) 0) : ℕ) : ℝ) ≤
          logSpace c₀ (n + s) 1 W + ((gBits (n + s + 1) (betaFor 1 ((n + s) * W)) : ℝ) + 1) +
            3 * ((gCost (n + s + 1) (betaFor 1 ((n + s) * W))
              (Am (n + s) W (pmClauses H sc tab) a) : ℕ) : ℝ) := by
      intro a ha
      have ha' : a ≤ (n + s) * W := le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) hsWN
      have h1 := PMRow_cost_sub (pmSub W) (Am (n + s) W (pmClauses H sc tab) a) (n + s + 1)
        (betaFor 1 ((n + s) * W)) (fun q r => pm_sub_cost W _ _ q r)
      have h1R : ((gCost (n + s + 1) (betaFor 1 ((n + s) * W))
          (RingCSP.Space2.rSubstAt (pmSub W) (Am (n + s) W (pmClauses H sc tab) a) 0) : ℕ) : ℝ) ≤
          ((gSpace (n + s + 1) (betaFor 1 ((n + s) * W))
            (Am (n + s) W (pmClauses H sc tab) a) : ℕ) : ℝ) +
            ((gBits (n + s + 1) (betaFor 1 ((n + s) * W)) : ℝ) + 1) +
            3 * ((gCost (n + s + 1) (betaFor 1 ((n + s) * W))
              (Am (n + s) W (pmClauses H sc tab) a) : ℕ) : ℝ) := by
        exact_mod_cast h1
      have h2 := hspaceM a ha'
      linarith
    have hsum2 := Finset.sum_le_sum hcost
    have hsum3 : ∑ a ∈ Finset.range (s * W + 1),
        (logSpace c₀ (n + s) 1 W + ((gBits (n + s + 1) (betaFor 1 ((n + s) * W)) : ℝ) + 1) +
          3 * ((gCost (n + s + 1) (betaFor 1 ((n + s) * W))
            (Am (n + s) W (pmClauses H sc tab) a) : ℕ) : ℝ)) =
        ((s * W + 1 : ℕ) : ℝ) * (logSpace c₀ (n + s) 1 W +
          ((gBits (n + s + 1) (betaFor 1 ((n + s) * W)) : ℝ) + 1)) +
        3 * ∑ a ∈ Finset.range (s * W + 1),
          ((gCost (n + s + 1) (betaFor 1 ((n + s) * W))
            (Am (n + s) W (pmClauses H sc tab) a) : ℕ) : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum,
        nsmul_eq_mul]
    have hgsub : ∑ a ∈ Finset.range (s * W + 1),
        ((gCost (n + s + 1) (betaFor 1 ((n + s) * W))
          (Am (n + s) W (pmClauses H sc tab) a) : ℕ) : ℝ) ≤ linBound c₀ (n + s) 1 W :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.le_iff_subset.1 (Finset.range_mono (Nat.add_le_add_right hsWN 1)))
        (fun _ _ _ => Nat.cast_nonneg _)) htimeM
    rw [hsum3, hcast] at hsum2
    linarith [hX, hgsub, hY, hY', hMZ, hfour, hfin]
  · -- space
    intro a ha
    have ha' : a ≤ (n + s) * W := le_trans ha hsWN
    have h1 := PMRow_space_sub (pmSub W) (Am (n + s) W (pmClauses H sc tab) a) (n + s + 1)
      (betaFor 1 ((n + s) * W)) (fun q => pm_sub_regs W q)
    have h1R : ((gSpace (n + s + 1) (betaFor 1 ((n + s) * W))
        (RingCSP.Space2.rSubstAt (pmSub W) (Am (n + s) W (pmClauses H sc tab) a) 0) : ℕ) : ℝ) ≤
        ((gSpace (n + s + 1) (betaFor 1 ((n + s) * W))
          (Am (n + s) W (pmClauses H sc tab) a) : ℕ) : ℝ) +
          2 * ((gBits (n + s + 1) (betaFor 1 ((n + s) * W)) : ℝ) + 1) := by
      exact_mod_cast h1
    have h2 := hspaceM a ha'
    have e : D₂ * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁ =
        L₀ * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁ +
          2 * (K1 * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁) := by
      rw [hD₂]; ring
    have hstep1 : logSpace c₀ (n + s) 1 W + 2 * ((gBits (n + s + 1) (betaFor 1 ((n + s) * W)) : ℝ) + 1) ≤
        D₂ * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁ := by
      rw [e]; linarith [hLS, hQ]
    have hstep2 : D₂ * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁ ≤
        cS * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ cS := by
      calc D₂ * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c₁
          ≤ D₂ * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ cS :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb3 hcS1) hD₂nn
        _ ≤ cS * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ cS :=
            mul_le_mul_of_nonneg_right hcSD (Real.rpow_nonneg (by linarith) _)
    have hmono : logSpace cS n 1 W ≤ logSpace cF n 1 W :=
      RingCSP.SpaceLogW2.logSpace_mono_c (by linarith) hcFS n 1 W
    rw [PMRow_logSpace_one cS n W] at hmono
    linarith [h1R, h2, hstep1, hstep2, hmono]

end RingCSP.SpaceLogW4
