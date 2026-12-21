module

public import RingCSP.Chrom.ChDefs

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

/-- Facts about `q > q₀ m`: `q ≥ 3` and `log₂(4 + m) < q²`. -/
private lemma LargeRate_q (m q : ℕ) (hq : q0 m < q) :
    3 ≤ q ∧ Real.logb 2 (4 + (m : ℝ)) < (q : ℝ) ^ 2 := by
  unfold q0 at hq
  set N := Nat.log 2 (4 + m) with hN
  have hN2 : 2 ≤ N := by
    rw [hN]
    have : 2 ^ 2 ≤ 4 + m := by omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  have hs : 1 ≤ Nat.sqrt N := Nat.le_sqrt.2 (by omega)
  refine ⟨by omega, ?_⟩
  have h1 : 4 + m < 2 ^ (N + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
  have h3 : N + 1 ≤ q * q := by nlinarith
  have hL : Real.logb 2 (4 + (m : ℝ)) < (N + 1 : ℕ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast h1
  calc Real.logb 2 (4 + (m : ℝ)) < (N + 1 : ℕ) := hL
    _ ≤ ((q * q : ℕ) : ℝ) := by exact_mod_cast h3
    _ = (q : ℝ) ^ 2 := by push_cast; ring

/-- The key estimate `2 log q / q ≤ 16 log L / √L`. -/
private lemma LargeRate_key (m q : ℕ) (hq : q0 m < q) :
    2 * Real.log q / q ≤
      16 * Real.log (Real.logb 2 (4 + (m : ℝ))) / Real.sqrt (Real.logb 2 (4 + (m : ℝ))) := by
  obtain ⟨hq3, hLq⟩ := LargeRate_q m q hq
  set L := Real.logb 2 (4 + (m : ℝ)) with hL
  have hL2 : 2 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num
  have hq3' : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt L ≤ q := by
    rw [Real.sqrt_le_left (by linarith)]; linarith
  have hlogL : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) hL2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqpos : (0 : ℝ) < q := by linarith
  by_cases h3 : Real.sqrt L ≤ 3
  · -- `log q / q ≤ log 3 / 3`
    have hA : Real.log q / q ≤ Real.log 3 / 3 :=
      Real.log_div_self_antitoneOn (Set.mem_Ici.2 he3) (Set.mem_Ici.2 (le_trans he3 hq3')) hq3'
    have h38 : Real.log 3 ≤ 8 * Real.log 2 := by
      rw [← Real.log_rpow (by norm_num)]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have hB : 16 * Real.log 2 / 3 ≤ 16 * Real.log L / Real.sqrt L := by
      rw [div_le_div_iff₀ (by norm_num) hsL]
      nlinarith
    calc 2 * Real.log q / q = 2 * (Real.log q / q) := by ring
      _ ≤ 2 * (Real.log 3 / 3) := by linarith
      _ ≤ 16 * Real.log 2 / 3 := by linarith
      _ ≤ _ := hB
  · push Not at h3
    have hA : Real.log q / q ≤ Real.log (Real.sqrt L) / Real.sqrt L :=
      Real.log_div_self_antitoneOn (Set.mem_Ici.2 (by linarith))
        (Set.mem_Ici.2 (by linarith)) hsq
    have hls : Real.log (Real.sqrt L) = Real.log L / 2 := by
      rw [Real.log_sqrt (by linarith)]
    have hlogLpos : 0 ≤ Real.log L := by linarith
    have : 0 ≤ Real.log L / Real.sqrt L := by positivity
    calc 2 * Real.log q / q = 2 * (Real.log q / q) := by ring
      _ ≤ 2 * (Real.log (Real.sqrt L) / Real.sqrt L) := by linarith
      _ = Real.log L / Real.sqrt L := by rw [hls]; ring
      _ ≤ 16 * Real.log L / Real.sqrt L := by
        rw [mul_div_assoc]; linarith

/-- **H23.** -/
theorem large_pow_le : ∃ A₂ : ℝ, 0 < A₂ ∧ ∀ m q : ℕ, q0 m < q →
    ((q ^ (2 * m / q) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (A₂ * chRate m) := by
  refine ⟨16, by norm_num, fun m q hq => ?_⟩
  have hkey := LargeRate_key m q hq
  obtain ⟨hq3, -⟩ := LargeRate_q m q hq
  have hq3' : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hqpos : (0 : ℝ) < q := by linarith
  set L := Real.logb 2 (4 + (m : ℝ)) with hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  -- `k ≤ 2m/q`
  have hk : ((2 * m / q : ℕ) : ℝ) ≤ 2 * m / q := by
    rw [le_div_iff₀ hqpos]
    have := Nat.div_mul_le_self (2 * m) q
    exact_mod_cast this
  rw [Nat.cast_pow, ← Real.exp_log (by positivity : (0 : ℝ) < (q : ℝ) ^ (2 * m / q)),
    ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (16 * chRate m))]
  apply Real.exp_le_exp.2
  rw [Real.log_pow, Real.log_rpow (by norm_num)]
  have hc : chRate m * Real.log 2 = m * (Real.log L / Real.sqrt L) := by
    unfold chRate
    rw [← hL, Real.logb]
    field_simp
  have hm : (0 : ℝ) ≤ m := by positivity
  calc ((2 * m / q : ℕ) : ℝ) * Real.log q ≤ (2 * m / q) * Real.log q :=
        mul_le_mul_of_nonneg_right hk hlogq
    _ = m * (2 * Real.log q / q) := by ring
    _ ≤ m * (16 * Real.log L / Real.sqrt L) := mul_le_mul_of_nonneg_left hkey hm
    _ = 16 * chRate m * Real.log 2 := by rw [mul_assoc, hc]; ring

end RingCSP.Chrom
