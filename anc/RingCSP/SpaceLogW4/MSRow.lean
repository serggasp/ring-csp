module

public import RingCSP.SpaceLogW4.MSShape
public import RingCSP.SpaceLogW4.MSCount
public import RingCSP.SpaceLogW4.MSSub
public import RingCSP.SpaceLogW.GenfunCostsLogW
public import RingCSP.SpaceLogW2.GArith
public import RingCSP.Space4.RSubstRun

@[expose] public section

namespace RingCSP.SpaceLogW4

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW4
open RingCSP.SpaceLogW2 RingCSP.Space2 RingCSP.Space4

/-- `K ≤ M ^ K` for `K ≥ 0` and `M ≥ 3` (since `e < 3 ≤ M` and `x + 1 ≤ e^x`). -/
theorem MSRow_le_rpow (K M : ℝ) (hK : 0 ≤ K) (hM : 3 ≤ M) : K ≤ M ^ K := by
  have he : Real.exp 1 ≤ M := by
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have h1 : Real.exp 1 ^ K ≤ M ^ K := Real.rpow_le_rpow (Real.exp_pos 1).le he hK
  rw [Real.exp_one_rpow] at h1
  have h2 := Real.add_one_le_exp K
  linarith

/-- `log₂ k ≤ k` for a positive natural number `k`. -/
theorem MSRow_logb_nat (k : ℕ) (hk : 0 < k) : Real.logb 2 (k : ℝ) ≤ k := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hk), Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self).le

/-- The bit count of the `β`-register bits of the substituted program is polynomial in `p`
and `log₂(W+2)`. -/
theorem MSRow_N_le (n p W : ℕ) (hnp : n ≤ p) (hp : 1 ≤ p) (hW : 1 ≤ W) :
    (((n + p + 1) * betaFor 1 (p * W) + 1 : ℕ) : ℝ) ≤
      9 * ((p : ℝ) + 1) ^ 2 * Real.logb 2 ((W : ℝ) + 2) := by
  have hWr : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hpr0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hL1 : 1 ≤ Real.logb 2 ((W : ℝ) + 2) := GArith_logb_ge_one (by linarith)
  have hb := RingCSP.SpaceLogW.betaFor_le_real 1 (p * W)
  have hpW : Real.logb 2 (((p * W : ℕ) : ℝ) + 2) ≤ ((p : ℝ) + 1) + Real.logb 2 ((W : ℝ) + 2) := by
    have h1 : (((p * W : ℕ) : ℝ) + 2) ≤ ((p : ℝ) + 1) * ((W : ℝ) + 2) := by
      push_cast; nlinarith
    have h2 := (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).mpr h1
    rw [Real.logb_mul (by positivity) (by positivity)] at h2
    have h3 : Real.logb 2 ((p : ℝ) + 1) ≤ (p : ℝ) + 1 := by
      have := MSRow_logb_nat (p + 1) (by omega)
      push_cast at this
      exact this
    linarith
  have hβ : ((betaFor 1 (p * W) : ℕ) : ℝ) ≤ ((p : ℝ) + 1) + Real.logb 2 ((W : ℝ) + 2) + 2 := by
    simp only [Nat.cast_one, one_mul] at hb
    linarith
  have hβ0 : (0 : ℝ) ≤ ((betaFor 1 (p * W) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpr : (n : ℝ) ≤ p := by exact_mod_cast hnp
  have hn : (n : ℝ) + p + 1 ≤ 2 * ((p : ℝ) + 1) := by linarith
  have hs : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith
  have hsL : (1 : ℝ) ≤ ((p : ℝ) + 1) ^ 2 * Real.logb 2 ((W : ℝ) + 2) := by
    have : (1 : ℝ) ≤ ((p : ℝ) + 1) ^ 2 := one_le_pow₀ hs
    nlinarith
  push_cast
  have hmul : ((n : ℝ) + p + 1) * ((betaFor 1 (p * W) : ℕ) : ℝ) ≤
      (2 * ((p : ℝ) + 1)) * (((p : ℝ) + 1) + Real.logb 2 ((W : ℝ) + 2) + 2) :=
    mul_le_mul hn hβ hβ0 (by positivity)
  have k1 : ((p : ℝ) + 1) ^ 2 ≤ ((p : ℝ) + 1) ^ 2 * Real.logb 2 ((W : ℝ) + 2) :=
    le_mul_of_one_le_right (by positivity) hL1
  have k2 : ((p : ℝ) + 1) * Real.logb 2 ((W : ℝ) + 2) ≤
      ((p : ℝ) + 1) ^ 2 * Real.logb 2 ((W : ℝ) + 2) := by nlinarith
  have k3 : ((p : ℝ) + 1) ≤ ((p : ℝ) + 1) ^ 2 * Real.logb 2 ((W : ℝ) + 2) := by nlinarith
  nlinarith

/-- Multiplying the `gBound` by `4` is absorbed by raising `c` by one (as `M ≥ 4`). -/
theorem MSRow_gBound_four (c : ℝ) (m W : ℕ) (hm : 1 ≤ m) (hW : 1 ≤ W) :
    4 * gBound c m W ≤ gBound (c + 1) m W := by
  unfold gBound
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hM4 : (4 : ℝ) ≤ (m : ℝ) + W + 2 := by linarith
  have hM0 : (0 : ℝ) < (m : ℝ) + W + 2 := by linarith
  have hx : c * m / Real.sqrt (Real.logb 2 (2 + m)) ≤
      (c + 1) * m / Real.sqrt (Real.logb 2 (2 + m)) := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have h2 : (2 : ℝ) ^ (c * m / Real.sqrt (Real.logb 2 (2 + m))) ≤
      (2 : ℝ) ^ ((c + 1) * m / Real.sqrt (Real.logb 2 (2 + m))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
  have hpow : ((m : ℝ) + W + 2) ^ (c + 1) = ((m : ℝ) + W + 2) ^ c * ((m : ℝ) + W + 2) := by
    rw [Real.rpow_add hM0, Real.rpow_one]
  rw [hpow]
  have hY : (0 : ℝ) ≤ ((m : ℝ) + W + 2) ^ c * ((m : ℝ) + W + 2) :=
    mul_nonneg (Real.rpow_nonneg hM0.le _) hM0.le
  have hX : (0 : ℝ) ≤ (2 : ℝ) ^ (c * m / Real.sqrt (Real.logb 2 (2 + m))) :=
    Real.rpow_nonneg (by norm_num) _
  calc 4 * ((2 : ℝ) ^ (c * m / Real.sqrt (Real.logb 2 (2 + m))) *
        ((m : ℝ) + W + 2) ^ c)
      ≤ ((m : ℝ) + W + 2) * ((2 : ℝ) ^ (c * m / Real.sqrt (Real.logb 2 (2 + m))) *
        ((m : ℝ) + W + 2) ^ c) :=
        mul_le_mul_of_nonneg_right hM4 (mul_nonneg hX (Real.rpow_nonneg hM0.le _))
    _ = (2 : ℝ) ^ (c * m / Real.sqrt (Real.logb 2 (2 + m))) *
        (((m : ℝ) + W + 2) ^ c * ((m : ℝ) + W + 2)) := by ring
    _ ≤ (2 : ℝ) ^ ((c + 1) * m / Real.sqrt (Real.logb 2 (2 + m))) *
        (((m : ℝ) + W + 2) ^ c * ((m : ℝ) + W + 2)) :=
        mul_le_mul_of_nonneg_right h2 hY

/-- Running the substituted program against one oracle (`k = 1`). -/
theorem MSRow_run {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (wt : Fin m → ℕ) (ν β : ℕ)
    (f : Polynomial ℤ) (P : List (RInstr (CQG (msShape F)))) :
    rrun (wOracleG wt ν β f) (rSubstAt (msSub F) P 0) 0 =
      rrun (costOracleG (msShape F) (msCost F wt) ν β f) P 0 :=
  rSubstAt_run (msSub F) P 1 (ms_sub_regs F) (wOracleG wt ν β f)
    (costOracleG (msShape F) (msCost F wt) ν β f) (fun q r regs => ms_sub_run F wt ν β f q r regs)
    0 (Nat.zero_le _)

/-- Bit cost of the substituted program: `(rNumRegs P + 1)(νβ+1) + 3 gCost P`. -/
theorem MSRow_gCost_sub {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (ν β : ℕ)
    (P : List (RInstr (CQG (msShape F)))) :
    gCost ν β (rSubstAt (msSub F) P 0) ≤ (rNumRegs P + 1) * (ν * β + 1) + 3 * gCost ν β P := by
  have h := rBitCost_rSubstAt_le (msSub F) P ((ν * β + 1) ^ 2) (ν * β + 1) 1
    (fun q r => ms_sub_cost F _ _ q r)
  unfold gCost gBits
  linarith

/-- Registers of the substituted program: `gSpace` grows by at most `2 (νβ+1)`. -/
theorem MSRow_gSpace_sub {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (ν β : ℕ)
    (P : List (RInstr (CQG (msShape F)))) :
    gSpace ν β (rSubstAt (msSub F) P 0) ≤ gSpace ν β P + 2 * (ν * β + 1) := by
  have h := rNumRegs_rSubstAt_le (msSub F) P 1 (ms_sub_regs F) le_rfl
  have h2 : (ν * β + 1) * rNumRegs (rSubstAt (msSub F) P 0) ≤
      (ν * β + 1) * (rNumRegs P + 1 + 1) := Nat.mul_le_mul_left _ h
  unfold gSpace gBits
  nlinarith

/-- Row (G) Max-SAT with clause weights (chain shape, substituted queries). -/
theorem tabGMaxSatLogW : TabGMaxSatLogW := by
  obtain ⟨c₀, hc₀, A₀, hA⟩ := RingCSP.SpaceLogW.corGenfunCostsLogW
  obtain ⟨C, hC1, hCt⟩ := gRow_time 3 3 (by norm_num) (by norm_num)
  have hcs1 : (1 : ℝ) ≤ c₀ + 20 := by linarith
  obtain ⟨c', hc'cs, hsp⟩ := gRow_space 3 (by norm_num) (c₀ + 20) hcs1
  obtain ⟨cf, hE_le, hCc_le, hc'_le⟩ : ∃ cf : ℝ, 2 + 4 * (c₀ + 20) ≤ cf ∧ C * c₀ ≤ cf ∧
      c' ≤ cf :=
    ⟨max (max (2 + 4 * (c₀ + 20)) (C * c₀)) c',
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_max_right _ _⟩
  have hcf0 : 0 ≤ cf := by linarith
  have hc'1 : (1 : ℝ) ≤ c' := by linarith
  refine ⟨cf + 1, by linarith, fun n m F W a => rSubstAt (msSub F) (A₀ (msShape F) W a) 0, ?_⟩
  intro n m F W hm hW hne hcov
  dsimp only
  have hred := ms_reduced F hm hne hcov
  obtain ⟨hcorr, htime, hspace⟩ := hA (msShape F) hred W hW
  have hp1 : 1 ≤ litOcc F := le_trans hm (ms_m_le F hne)
  have hmp : m ≤ litOcc F := ms_m_le F hne
  have hnp : n ≤ litOcc F := ms_n_le F hcov
  obtain ⟨hw1, hw2, hB1, hB2⟩ := ms_width F hm hne
  have hWr : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hpr : (1 : ℝ) ≤ litOcc F := by exact_mod_cast hp1
  have hWle : (W : ℝ) ≤ 3 * ((litOcc F : ℝ) + 1) * W := by nlinarith
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (msShape F).totalWidth := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = Real.logb 2 ((W : ℝ) + 2) := ⟨_, rfl⟩
  rw [← hTdef] at hw1 hw2 htime
  rw [← hTdef, ← hℓdef] at hspace
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef]
    exact GArith_logb_ge_one (by linarith)
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (litOcc F : ℝ) + W + 2 := ⟨_, rfl⟩
  have hM3 : (3 : ℝ) ≤ M := by rw [hMdef]; linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hTM : T + 1 ≤ M ^ 2 := by
    rw [hMdef]; nlinarith
  have hℓM : ℓ ≤ M := by
    have h := MSRow_logb_nat (W + 2) (by omega)
    push_cast at h
    rw [hℓdef, hMdef]
    have : (0 : ℝ) ≤ litOcc F := Nat.cast_nonneg _
    linarith
  -- the constants
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = (T + 1) ^ (c₀ + 20) * ℓ ^ (c₀ + 20) := ⟨_, rfl⟩
  have hQnn : 0 ≤ Q := by
    rw [hQdef]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hℓ0 _)
  have hQQ0 : (T + 1) ^ c₀ * ℓ ^ c₀ ≤ Q := by
    rw [hQdef]
    apply mul_le_mul
    · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    · exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
    · exact Real.rpow_nonneg hℓ0 _
    · exact Real.rpow_nonneg (by linarith) _
  have hpℓQ : ((litOcc F : ℝ) + 1) ^ 2 * ℓ ≤ Q := by
    have h1 : ((litOcc F : ℝ) + 1) ^ 2 ≤ (T + 1) ^ (c₀ + 20) := by
      calc ((litOcc F : ℝ) + 1) ^ 2 ≤ (T + 1) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ = (T + 1) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
        _ ≤ (T + 1) ^ (c₀ + 20) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have h2 : ℓ ≤ ℓ ^ (c₀ + 20) := by
      calc ℓ = ℓ ^ (1 : ℝ) := (Real.rpow_one ℓ).symm
        _ ≤ ℓ ^ (c₀ + 20) := Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
    rw [hQdef]
    exact mul_le_mul h1 h2 hℓ0 (Real.rpow_nonneg (by linarith) _)
  have hQM : Q ≤ M ^ (3 * (c₀ + 20)) := by
    have hA1 : (T + 1) ^ (c₀ + 20) ≤ M ^ (2 * (c₀ + 20)) := by
      calc (T + 1) ^ (c₀ + 20) ≤ (M ^ 2) ^ (c₀ + 20) :=
            Real.rpow_le_rpow (by linarith) hTM (by linarith)
        _ = M ^ (2 * (c₀ + 20)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
            norm_num
    have hA2 : ℓ ^ (c₀ + 20) ≤ M ^ (c₀ + 20) :=
      Real.rpow_le_rpow hℓ0 hℓM (by linarith)
    rw [hQdef]
    calc (T + 1) ^ (c₀ + 20) * ℓ ^ (c₀ + 20) ≤ M ^ (2 * (c₀ + 20)) * M ^ (c₀ + 20) :=
          mul_le_mul hA1 hA2 (Real.rpow_nonneg hℓ0 _) (Real.rpow_nonneg hM0.le _)
      _ = M ^ (3 * (c₀ + 20)) := by
          rw [← Real.rpow_add hM0]
          congr 1
          ring
  -- the bit count
  have hNr : (((costNu (msShape F)) * (costBeta (msShape F) W) + 1 : ℕ) : ℝ) ≤
      9 * Q := by
    have h := MSRow_N_le n (litOcc F) W hnp hp1 hW
    rw [ms_costNu F, ms_costBeta F W]
    rw [hℓdef] at *
    push_cast at h ⊢
    nlinarith [hpℓQ]
  have hNr' : (costNu (msShape F) : ℝ) * (costBeta (msShape F) W : ℝ) + 1 ≤ 9 * Q := by
    have := hNr
    push_cast at this
    exact this
  have hgs_a : ∀ a, a ≤ litOcc F * W →
      ((gSpace (costNu (msShape F)) (costBeta (msShape F) W) (A₀ (msShape F) W a) : ℕ) : ℝ) ≤
        c₀ * ((T + 1) ^ c₀ * ℓ ^ c₀) := by
    intro a ha
    have h := hspace a ha
    calc _ ≤ c₀ * (T + 1) ^ c₀ * ℓ ^ c₀ := h
      _ = c₀ * ((T + 1) ^ c₀ * ℓ ^ c₀) := by ring
  have hcQ : c₀ * ((T + 1) ^ c₀ * ℓ ^ c₀) ≤ c₀ * Q :=
    mul_le_mul_of_nonneg_left hQQ0 hc₀.le
  have hgt_a : ∀ a, a ≤ litOcc F * W →
      ((gCost (costNu (msShape F)) (costBeta (msShape F) W)
          (rSubstAt (msSub F) (A₀ (msShape F) W a) 0) : ℕ) : ℝ) ≤
        (c₀ + 20) * Q + 3 * ((gCost (costNu (msShape F)) (costBeta (msShape F) W)
          (A₀ (msShape F) W a) : ℕ) : ℝ) := by
    intro a ha
    have h1 := MSRow_gCost_sub F (costNu (msShape F)) (costBeta (msShape F) W)
      (A₀ (msShape F) W a)
    have h1r : ((gCost (costNu (msShape F)) (costBeta (msShape F) W)
          (rSubstAt (msSub F) (A₀ (msShape F) W a) 0) : ℕ) : ℝ) ≤
        ((rNumRegs (A₀ (msShape F) W a) : ℝ) + 1) *
          ((costNu (msShape F) : ℝ) * (costBeta (msShape F) W : ℝ) + 1) +
          3 * ((gCost (costNu (msShape F)) (costBeta (msShape F) W)
            (A₀ (msShape F) W a) : ℕ) : ℝ) := by
      exact_mod_cast h1
    have hSP : ((gSpace (costNu (msShape F)) (costBeta (msShape F) W)
          (A₀ (msShape F) W a) : ℕ) : ℝ) =
        ((costNu (msShape F) : ℝ) * (costBeta (msShape F) W : ℝ) + 1) *
          (rNumRegs (A₀ (msShape F) W a) : ℝ) := by
      unfold gSpace gBits
      push_cast
      ring
    have hgs := hgs_a a ha
    linarith
  have hgsp_a : ∀ a, a ≤ litOcc F * W →
      ((gSpace (costNu (msShape F)) (costBeta (msShape F) W)
          (rSubstAt (msSub F) (A₀ (msShape F) W a) 0) : ℕ) : ℝ) ≤ (c₀ + 20) * Q := by
    intro a ha
    have h2 := MSRow_gSpace_sub F (costNu (msShape F)) (costBeta (msShape F) W)
      (A₀ (msShape F) W a)
    have h2r : ((gSpace (costNu (msShape F)) (costBeta (msShape F) W)
          (rSubstAt (msSub F) (A₀ (msShape F) W a) 0) : ℕ) : ℝ) ≤
        ((gSpace (costNu (msShape F)) (costBeta (msShape F) W)
          (A₀ (msShape F) W a) : ℕ) : ℝ) +
          2 * ((costNu (msShape F) : ℝ) * (costBeta (msShape F) W : ℝ) + 1) := by
      exact_mod_cast h2
    have hgs := hgs_a a ha
    linarith
  -- the time sum over the (larger) range `p W + 1`
  have hsum_t : ∑ a ∈ Finset.range (litOcc F * W + 1),
      ((gCost (costNu (msShape F)) (costBeta (msShape F) W)
          (rSubstAt (msSub F) (A₀ (msShape F) W a) 0) : ℕ) : ℝ) ≤
      ∑ a ∈ Finset.range (litOcc F * W + 1), ((c₀ + 20) * Q + 3 *
          ((gCost (costNu (msShape F)) (costBeta (msShape F) W)
            (A₀ (msShape F) W a) : ℕ) : ℝ)) :=
    Finset.sum_le_sum (fun a ha => hgt_a a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum_t
  push_cast at hsum_t
  have hsumg : ∑ a ∈ Finset.range (litOcc F * W + 1),
      ((gCost (costNu (msShape F)) (costBeta (msShape F) W) (A₀ (msShape F) W a) : ℕ) : ℝ) ≤
      gBound (C * c₀) (litOcc F) W :=
    le_trans htime (hCt c₀ hc₀.le T (msShape F).maxWidth (litOcc F) W W hp1 hW hw1 hw2 hB1 hB2
      hWle)
  have hpart : ((litOcc F : ℝ) * W + 1) * ((c₀ + 20) * Q) ≤ M ^ (2 + 4 * (c₀ + 20)) := by
    have hpW' : (litOcc F : ℝ) * W + 1 ≤ M ^ (2 : ℝ) := by
      rw [Real.rpow_two, hMdef]
      nlinarith [sq_nonneg (litOcc F : ℝ), sq_nonneg (W : ℝ)]
    have hcsM : (c₀ + 20) ≤ M ^ (c₀ + 20) := MSRow_le_rpow _ _ (by linarith) hM3
    have hpos1 : (0 : ℝ) ≤ (litOcc F : ℝ) * W + 1 := by positivity
    calc ((litOcc F : ℝ) * W + 1) * ((c₀ + 20) * Q)
        ≤ M ^ (2 : ℝ) * (M ^ (c₀ + 20) * M ^ (3 * (c₀ + 20))) :=
          mul_le_mul hpW' (mul_le_mul hcsM hQM hQnn (Real.rpow_nonneg hM0.le _))
            (mul_nonneg (by linarith) hQnn) (Real.rpow_nonneg hM0.le _)
      _ = M ^ (2 + 4 * (c₀ + 20)) := by
          rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]
          congr 1
          ring
  have hgB : ∀ c : ℝ, 0 ≤ c → M ^ c ≤ gBound c (litOcc F) W := by
    intro c hc
    unfold gBound
    rw [hMdef]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * (litOcc F : ℝ) /
        Real.sqrt (Real.logb 2 (2 + (litOcc F : ℝ)))) := by
      apply Real.one_le_rpow (by norm_num)
      exact div_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
    have h2 : (0 : ℝ) ≤ ((litOcc F : ℝ) + W + 2) ^ c :=
      Real.rpow_nonneg (by positivity) _
    exact le_mul_of_one_le_left h2 h1
  have hME : M ^ (2 + 4 * (c₀ + 20)) ≤ gBound cf (litOcc F) W :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hE_le) (hgB cf hcf0)
  have hgmono : gBound (C * c₀) (litOcc F) W ≤ gBound cf (litOcc F) W :=
    gBound_mono_c hCc_le _ _
  have hfour := MSRow_gBound_four cf (litOcc F) W hp1 hW
  have hmp' : m * W ≤ litOcc F * W := Nat.mul_le_mul_right W hmp
  have hsub : ∑ a ∈ Finset.range (m * W + 1),
      ((gCost (costNu (msShape F)) (costBeta (msShape F) W)
          (rSubstAt (msSub F) (A₀ (msShape F) W a) 0) : ℕ) : ℝ) ≤
      ∑ a ∈ Finset.range (litOcc F * W + 1),
      ((gCost (costNu (msShape F)) (costBeta (msShape F) W)
          (rSubstAt (msSub F) (A₀ (msShape F) W a) 0) : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hmp' 1))
      (fun i _ _ => Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · intro wt hwt f hf a ha
    have hf' : IsGaloisModulus 2 (costBeta (msShape F) W) f := by
      rw [ms_costBeta F W]
      exact hf
    have ha' : a ≤ (msShape F).m * W := le_trans ha hmp'
    have key : ∀ ν β : ℕ, costNu (msShape F) = ν → costBeta (msShape F) W = β →
        ∃ u : ZMod (2 ^ ν), algebraMap (ZMod (2 ^ ν)) (GalRing 2 ν f) u =
          rrun (costOracleG (msShape F) (msCost F wt) ν β f) (A₀ (msShape F) W a) 0 ∧
          u.val = costCount (msShape F) (msCost F wt) a := by
      intro ν β hν hβ
      subst hν hβ
      exact hcorr (msCost F wt) (ms_cost_le F wt W hwt) f hf' a ha'
    obtain ⟨u, hu1, hu2⟩ := key (n + litOcc F + 1) (betaFor 1 (litOcc F * W))
      (ms_costNu F) (ms_costBeta F W)
    refine ⟨u, ?_, ?_⟩
    · rw [MSRow_run F wt _ _ f]
      exact hu1
    · rw [hu2, ms_count F wt a]
  · rw [← ms_costNu F, ← ms_costBeta F W]
    linarith [hsub, hsum_t, hsumg, hpart, hME, hgmono, hfour]
  · intro a ha
    rw [← ms_costNu F, ← ms_costBeta F W]
    have hA' : a ≤ litOcc F * W := le_trans ha hmp'
    have hgS := hsp T (litOcc F) W W hW hT0 hw2 hWle
    rw [← hℓdef] at hgS
    have hmono := gSpaceB_mono_c hc'1 (by linarith : c' ≤ cf + 1) (litOcc F) W
    have hQeq : (c₀ + 20) * Q = (c₀ + 20) * (T + 1) ^ (c₀ + 20) * ℓ ^ (c₀ + 20) := by
      rw [hQdef]
      ring
    linarith [hgsp_a a hA']

end RingCSP.SpaceLogW4
