/-
Proofs of the arithmetic statements of thm:tandon-width: `TWBlockCountM` (the block count and the
scope bound) and `TWParamsM` (running-time arithmetic). For `TWParamsM`, with `y = N + L`,
`ℓ = ℓ_w = log₂(2 + r)`, `r = (S+L)/max{B', (S+L)^{4/5}}` and a numerator `Num ≥ max{y, Nλ}` of
`E`: `max{y^{4/5}, B'} √ℓ ≤ 3y`, `log₂(2 + s/d) ≥ ℓ/(1 + log₂ c0)`, and a case split
`y ≤ N²` / `y > N²` for the count of instances (`y ≤ S⁵` / `y > S⁵` for `τ̂`). Does not depend on
`TandonHyp`.
-/
import PaperII.Spec.Batch5
import PaperII.Proofs.WideExponents

namespace PaperII.Batch5
namespace TWParamsProof

open Real
open PaperII.Batch1.WideExponentsProof (one_le_lam ell_le)

lemma blockCount (L Bw : ℝ) (hL : 0 < L) (hB : 1 ≤ Bw) (_hBL : Bw ≤ L) :
    let J : ℕ := ⌈min (L ^ ((1 : ℝ) / 4)) (L / Bw)⌉₊
    1 ≤ J ∧ (J : ℝ) ≤ L ^ ((1 : ℝ) / 4) + 1 ∧
    L / J + Bw ≤ 2 * max (L ^ ((3 : ℝ) / 4)) Bw := by
  intro J
  have h4 : 0 < L ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hL _
  have hd : 0 < L / Bw := div_pos hL (by linarith)
  have hm : 0 < min (L ^ ((1 : ℝ) / 4)) (L / Bw) := lt_min h4 hd
  have hJ1 : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
  have hJge : min (L ^ ((1 : ℝ) / 4)) (L / Bw) ≤ J := Nat.le_ceil _
  have hJlt : (J : ℝ) < min (L ^ ((1 : ℝ) / 4)) (L / Bw) + 1 := Nat.ceil_lt_add_one hm.le
  refine ⟨hJ1, ?_, ?_⟩
  · linarith [min_le_left (L ^ ((1 : ℝ) / 4)) (L / Bw)]
  · have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ1
    have hLJ : L / J ≤ max (L ^ ((3 : ℝ) / 4)) Bw := by
      rcases min_choice (L ^ ((1 : ℝ) / 4)) (L / Bw) with hc | hc <;> rw [hc] at hJge
      · have : L / J ≤ L / L ^ ((1 : ℝ) / 4) := div_le_div_of_nonneg_left hL.le h4 hJge
        have heq : L / L ^ ((1 : ℝ) / 4) = L ^ ((3 : ℝ) / 4) := by
          rw [div_eq_iff h4.ne', ← Real.rpow_add hL]; norm_num
        rw [heq] at this; exact this.trans (le_max_left _ _)
      · have : L / J ≤ L / (L / Bw) := div_le_div_of_nonneg_left hL.le hd hJge
        rw [div_div_cancel₀ hL.ne'] at this; exact this.trans (le_max_right _ _)
    linarith [le_max_right (L ^ ((3 : ℝ) / 4)) Bw]

/-! ### Analytic helpers for `TWParamsM` -/

lemma logb_le_rpow {z ε : ℝ} (hz : 0 ≤ z) (hε : 0 < ε) : logb 2 z ≤ 2 * z ^ ε / ε := by
  have h1 := Real.log_le_rpow_div hz hε
  have hl := Real.log_two_gt_d9
  have hpos : 0 ≤ z ^ ε / ε := div_nonneg (Real.rpow_nonneg hz _) hε.le
  unfold logb
  rcases le_or_gt (log z) 0 with h | h
  · have : log z / log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by linarith)
    have : 0 ≤ 2 * z ^ ε / ε := div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hz _)) hε.le
    linarith
  · rw [div_le_iff₀ (by linarith)]
    have : 2 * z ^ ε / ε = 2 * (z ^ ε / ε) := by ring
    rw [this]; nlinarith

lemma one_le_logb_two_add {r : ℝ} (hr : 0 ≤ r) : 1 ≤ logb 2 (2 + r) := by
  rw [← logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
  exact logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)

lemma sqrt_logb_le {t ℓ : ℝ} (ht : 1 ≤ t) (hℓ : ℓ ≤ logb 2 (2 + t)) : √ℓ ≤ 3 * t := by
  have h1 := logb_le_rpow (z := 2 + t) (ε := 1 / 2) (by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have h2 : 2 * √(2 + t) / (1 / 2) ≤ 9 * t ^ 2 := by
    have hs : √(2 + t) ≤ 9 / 4 * t ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have h2 : t ≤ t ^ 2 := by nlinarith
      have h4 : t ^ 2 ≤ (t ^ 2) ^ 2 := by nlinarith
      nlinarith
    linarith
  calc √ℓ ≤ √(9 * t ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 3 * t := by
      rw [show 9 * t ^ 2 = (3 * t) ^ 2 by ring, Real.sqrt_sq (by linarith)]

lemma rpow_split {y : ℝ} (hy : 0 < y) : y ^ ((4 : ℝ) / 5) * y ^ ((1 : ℝ) / 5) = y := by
  rw [← Real.rpow_add hy]; norm_num

/-- The core estimate shared by both bounds. -/
lemma core (c0 : ℝ) (hc0 : 1 ≤ c0) (y Num ℓ r B' s d β : ℝ) (hy : 1 ≤ y) (hNum : y ≤ Num)
    (hr : 0 ≤ r) (hℓ : ℓ = logb 2 (2 + r)) (hB : 1 ≤ B') (hBy : B' ≤ y)
    (hr5 : r ≤ y ^ ((1 : ℝ) / 5)) (hrB : r * B' ≤ y) (hsN : s ≤ c0 * Num) (hsy : y ≤ s)
    (hd : 1 ≤ d) (hdD : d ≤ c0 * max (y ^ ((4 : ℝ) / 5)) B') (hβ : β ≤ c0 * max (y ^ ((4 : ℝ) / 5)) B') :
    β + s / √(logb 2 (2 + s / d)) ≤ (3 * c0 + c0 * √(1 + logb 2 c0)) * (Num / √ℓ) ∧
      y ^ ((4 : ℝ) / 5) ≤ 3 * (Num / √ℓ) ∧ max (y ^ ((4 : ℝ) / 5)) B' ≤ 3 * (Num / √ℓ) := by
  have hy0 : 0 < y := by linarith
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ one_le_logb_two_add hr
  have hsq : 0 < √ℓ := Real.sqrt_pos.mpr (by linarith)
  have hy45 : 0 < y ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos hy0 _
  have hy15 : 1 ≤ y ^ ((1 : ℝ) / 5) := Real.one_le_rpow hy (by norm_num)
  -- (A) `y^{4/5} √ℓ ≤ 3y`
  have hA : y ^ ((4 : ℝ) / 5) * √ℓ ≤ 3 * y := by
    have : √ℓ ≤ 3 * y ^ ((1 : ℝ) / 5) := sqrt_logb_le hy15 (by
      rw [hℓ]; exact logb_le_logb_of_le (by norm_num) (by linarith) (by linarith))
    calc y ^ ((4 : ℝ) / 5) * √ℓ ≤ y ^ ((4 : ℝ) / 5) * (3 * y ^ ((1 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left this hy45.le
      _ = 3 * y := by rw [mul_left_comm, rpow_split hy0]
  -- (B) `B' √ℓ ≤ 3y`
  have hB' : B' * √ℓ ≤ 3 * y := by
    have ht : 1 ≤ y / B' := by rw [le_div_iff₀ (by linarith)]; linarith
    have hrt : r ≤ y / B' := by rw [le_div_iff₀ (by linarith)]; exact hrB
    have : √ℓ ≤ 3 * (y / B') := sqrt_logb_le ht (by
      rw [hℓ]; exact logb_le_logb_of_le (by norm_num) (by linarith) (by linarith))
    calc B' * √ℓ ≤ B' * (3 * (y / B')) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 3 * y := by field_simp
  have hD : max (y ^ ((4 : ℝ) / 5)) B' * √ℓ ≤ 3 * Num := by
    rcases max_choice (y ^ ((4 : ℝ) / 5)) B' with h | h <;> rw [h] <;> linarith
  have hD' : max (y ^ ((4 : ℝ) / 5)) B' ≤ 3 * (Num / √ℓ) := by
    rw [mul_div_assoc', le_div_iff₀ hsq]; exact hD
  have hA' : y ^ ((4 : ℝ) / 5) ≤ 3 * (Num / √ℓ) := (le_max_left _ _).trans hD'
  refine ⟨?_, hA', hD'⟩
  -- (C) `log₂(2 + s/d) ≥ ℓ / (1 + log₂ c0)`
  set lc := logb 2 c0 with hlc
  have hlc0 : 0 ≤ lc := Real.logb_nonneg (by norm_num) hc0
  have hDpos : 0 < max (y ^ ((4 : ℝ) / 5)) B' := lt_of_lt_of_le hy45 (le_max_left _ _)
  have hyD : r ≤ y / max (y ^ ((4 : ℝ) / 5)) B' := by
    rw [le_div_iff₀ hDpos]
    rcases max_choice (y ^ ((4 : ℝ) / 5)) B' with h | h <;> rw [h]
    · calc r * y ^ ((4 : ℝ) / 5) ≤ y ^ ((1 : ℝ) / 5) * y ^ ((4 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right hr5 hy45.le
        _ = y := by rw [mul_comm, rpow_split hy0]
    · exact hrB
  have hsd : r / c0 ≤ s / d := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 : r * max (y ^ ((4 : ℝ) / 5)) B' ≤ y := (le_div_iff₀ hDpos).mp hyD
    have h2 : r * d ≤ r * (c0 * max (y ^ ((4 : ℝ) / 5)) B') := mul_le_mul_of_nonneg_left hdD hr
    nlinarith
  have hlog1 : 1 ≤ logb 2 (2 + s / d) := one_le_logb_two_add (div_nonneg (by linarith) (by linarith))
  have hlog2 : ℓ - lc ≤ logb 2 (2 + s / d) := by
    have h1 : (2 + r) / c0 ≤ 2 + s / d := by
      rw [div_le_iff₀ (by linarith)]
      have : r ≤ s / d * c0 := by rw [div_le_iff₀ (by linarith)] at hsd; linarith
      nlinarith
    have h2 := logb_le_logb_of_le (b := 2) (by norm_num) (div_pos (by linarith) (by linarith)) h1
    rw [Real.logb_div (by linarith) (by linarith)] at h2
    rw [hℓ]; linarith
  have hκ : ℓ ≤ (1 + lc) * logb 2 (2 + s / d) := by
    rcases le_or_gt ℓ (1 + lc) with h | h
    · nlinarith
    · nlinarith
  have hpos1 : 0 < logb 2 (2 + s / d) := by linarith
  have hC : s / √(logb 2 (2 + s / d)) ≤ c0 * √(1 + lc) * (Num / √ℓ) := by
    have hsq2 : √ℓ ≤ √(1 + lc) * √(logb 2 (2 + s / d)) := by
      rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt hκ
    have hs0 : 0 ≤ s := by linarith
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos1)]
    calc s ≤ c0 * Num := hsN
      _ = c0 * (Num / √ℓ) * √ℓ := by field_simp
      _ ≤ c0 * (Num / √ℓ) * (√(1 + lc) * √(logb 2 (2 + s / d))) :=
          mul_le_mul_of_nonneg_left hsq2 (by
            have : 0 ≤ Num := by linarith
            positivity)
      _ = c0 * √(1 + lc) * (Num / √ℓ) * √(logb 2 (2 + s / d)) := by ring
  have hβ' : β ≤ 3 * c0 * (Num / √ℓ) := by
    calc β ≤ c0 * max (y ^ ((4 : ℝ) / 5)) B' := hβ
      _ ≤ c0 * (3 * (Num / √ℓ)) := mul_le_mul_of_nonneg_left hD' (by linarith)
      _ = 3 * c0 * (Num / √ℓ) := by ring
  nlinarith

lemma two_mul_le_two_pow (n : ℕ) (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · rw [pow_succ]; have := ih hk; omega

lemma lam_le_ell (S : ℕ) : lam S ≤ ell S := by
  have : 1 ≤ ell S := Nat.clog_pos (by norm_num) (by omega)
  exact Nat.clog_le_of_le_pow (two_mul_le_two_pow _ this)

lemma ell_le_succ (S : ℕ) : ell S ≤ S + 1 := by
  refine Nat.clog_le_of_le_pow ?_
  have := Nat.lt_two_pow_self (n := S + 1)
  rw [pow_succ]; have := Nat.one_le_two_pow (n := S); omega

lemma logb_le_ell (S : ℕ) : logb 2 ((S : ℝ) + 2) ≤ ell S := by
  have h := Nat.le_pow_clog (b := 2) (by norm_num) (S + 2)
  have h' : ((S : ℝ) + 2) ≤ (2 : ℝ) ^ (ell S : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast h
  have := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h'
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this

lemma logb_cube_le {N : ℝ} (hN : 1 ≤ N) :
    logb 2 (N + 2) * √(logb 2 (N + 2)) ≤ 27 * √N := by
  set l := logb 2 (N + 2)
  have hl1 : 1 ≤ l := by
    have := one_le_logb_two_add (r := N) (by linarith); rwa [add_comm] at this
  have h1 := logb_le_rpow (z := N + 2) (ε := 1 / 3) (by linarith) (by norm_num)
  have hz : 0 ≤ (N + 2) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  have h3 : ((N + 2) ^ ((1 : ℝ) / 3)) ^ 3 = N + 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hl3 : l ^ 3 ≤ 216 * (N + 2) := by
    have : l ≤ 6 * (N + 2) ^ ((1 : ℝ) / 3) := by linarith
    calc l ^ 3 ≤ (6 * (N + 2) ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
      _ = 216 * (N + 2) := by rw [mul_pow, h3]; norm_num
  have e1 : l * √l = √(l ^ 3) := by
    rw [show l ^ 3 = l ^ 2 * l by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  have e2 : 27 * √N = √(729 * N) := by
    rw [Real.sqrt_mul (by norm_num), show (729 : ℝ) = 27 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e1, e2]
  exact Real.sqrt_le_sqrt (by linarith)

lemma rpow_le_of_le {y : ℝ} (hy : 1 ≤ y) {a b : ℝ} (hab : a ≤ b) : y ^ a ≤ y ^ b :=
  Real.rpow_le_rpow_of_exponent_le hy hab

/-- The count of instances is `O(E)`. -/
lemma cnt_bound (c0 : ℝ) (hc0 : 1 ≤ c0) (N y lm mu E : ℝ) (hN : 1 ≤ N) (hNy : N ≤ y)
    (hlam1 : 1 ≤ lm) (hlam : lm ≤ logb 2 (N + 2) + 1) (hmu0 : 0 ≤ mu) (hmu : mu ≤ c0 * (y + 1))
    (hE1 : y ^ ((4 : ℝ) / 5) ≤ 3 * E)
    (hE2 : y ≤ N ^ 2 → N * lm / √(logb 2 (N + 2)) ≤ E) :
    N / logb 2 (N + 2) + √N * lm * logb 2 (N + mu + 2) ≤
      30000 * (logb 2 (c0 + 1) + 2) * (E + 1) := by
  set a := logb 2 (c0 + 1) with ha
  have ha0 : 0 ≤ a := Real.logb_nonneg (by norm_num) (by linarith)
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  set l := logb 2 (N + 2) with hl
  have hl1 : 1 ≤ l := by
    have := one_le_logb_two_add (r := N) (by linarith); rwa [add_comm] at this
  have hE0 : 0 ≤ E := by
    have : 0 < y ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos hy0 _
    linarith
  -- `log₂(N + μ' + 2) ≤ a + log₂(y + 2)`
  have hlogmu : logb 2 (N + mu + 2) ≤ a + logb 2 (y + 2) := by
    have h1 : N + mu + 2 ≤ (c0 + 1) * (y + 2) := by nlinarith
    have h2 := logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) h1
    rwa [Real.logb_mul (by linarith) (by linarith)] at h2
  have hsN : 0 ≤ √N := Real.sqrt_nonneg _
  have hNsq : √N * √N = N := Real.mul_self_sqrt (by linarith)
  have hsl : 0 < √l := Real.sqrt_pos.mpr (by linarith)
  have hT1N : N / l ≤ N := div_le_self (by linarith) hl1
  rcases le_or_gt y (N ^ 2) with hcase | hcase
  · have hE := hE2 hcase
    -- `T1 ≤ E`
    have hsll : √l ≤ l := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hT1 : N / l ≤ E := by
      calc N / l ≤ N / √l := div_le_div_of_nonneg_left (by linarith) hsl hsll
        _ ≤ N * lm / √l := div_le_div_of_nonneg_right (by nlinarith) hsl.le
        _ ≤ E := hE
    -- `T2 ≤ 27 (a + 2) E`
    have hy2 : logb 2 (y + 2) ≤ 2 * l := by
      have h1 : y + 2 ≤ (N + 2) ^ 2 := by nlinarith
      have h2 := logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) h1
      rw [Real.logb_pow] at h2; push_cast at h2; linarith
    have hcube := logb_cube_le hN
    have hlog : logb 2 (N + mu + 2) ≤ (a + 2) * l := by nlinarith
    have hkey : √N * l ≤ 27 * (N / √l) := by
      rw [mul_div_assoc', le_div_iff₀ hsl]
      calc √N * l * √l = √N * (l * √l) := by ring
        _ ≤ √N * (27 * √N) := mul_le_mul_of_nonneg_left hcube hsN
        _ = 27 * N := by rw [mul_left_comm, hNsq]
    have hT2 : √N * lm * logb 2 (N + mu + 2) ≤ 27 * (a + 2) * E := by
      calc √N * lm * logb 2 (N + mu + 2) ≤ √N * lm * ((a + 2) * l) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = (a + 2) * lm * (√N * l) := by ring
        _ ≤ (a + 2) * lm * (27 * (N / √l)) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = 27 * (a + 2) * (N * lm / √l) := by ring
        _ ≤ 27 * (a + 2) * E := mul_le_mul_of_nonneg_left hE (by positivity)
    nlinarith
  · -- `y > N²`
    have hN45 : N ≤ y ^ ((4 : ℝ) / 5) := by
      have h1 : N = (N ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rw [h1]
      calc (N ^ 2) ^ ((1 : ℝ) / 2) ≤ y ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hcase.le (by norm_num)
        _ ≤ y ^ ((4 : ℝ) / 5) := rpow_le_of_le hy1 (by norm_num)
    have hsqN : √N ≤ y ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow]
      have h1 : N ^ ((1 : ℝ) / 2) = (N ^ 2) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rw [h1]; exact Real.rpow_le_rpow (by positivity) hcase.le (by norm_num)
    set m := logb 2 (y + 2) with hm
    have hm1 : 1 ≤ m := by
      have := one_le_logb_two_add (r := y) (by linarith); rwa [add_comm] at this
    have hlm : l ≤ m := logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    have hmb : m ≤ 20 * (y + 2) ^ ((1 : ℝ) / 10) := by
      have := logb_le_rpow (z := y + 2) (ε := 1 / 10) (by linarith) (by norm_num)
      linarith
    have h3y : (y + 2) ^ ((1 : ℝ) / 10) ≤ 3 * y ^ ((1 : ℝ) / 10) := by
      calc (y + 2) ^ ((1 : ℝ) / 10) ≤ (3 * y) ^ ((1 : ℝ) / 10) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = 3 ^ ((1 : ℝ) / 10) * y ^ ((1 : ℝ) / 10) := Real.mul_rpow (by norm_num) hy0.le
        _ ≤ 3 * y ^ ((1 : ℝ) / 10) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hy0.le _)
            calc (3 : ℝ) ^ ((1 : ℝ) / 10) ≤ 3 ^ (1 : ℝ) := rpow_le_of_le (by norm_num) (by norm_num)
              _ = 3 := Real.rpow_one 3
    have hy10 : 0 ≤ y ^ ((1 : ℝ) / 10) := Real.rpow_nonneg hy0.le _
    have hm2 : m ^ 2 ≤ 3600 * y ^ ((1 : ℝ) / 5) := by
      have : m ≤ 60 * y ^ ((1 : ℝ) / 10) := by linarith
      have e : (y ^ ((1 : ℝ) / 10)) ^ 2 = y ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
      calc m ^ 2 ≤ (60 * y ^ ((1 : ℝ) / 10)) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
        _ = 3600 * y ^ ((1 : ℝ) / 5) := by rw [mul_pow, e]; norm_num
    have hpow : y ^ ((1 : ℝ) / 4) * y ^ ((1 : ℝ) / 5) ≤ y ^ ((4 : ℝ) / 5) := by
      rw [← Real.rpow_add hy0]; exact rpow_le_of_le hy1 (by norm_num)
    have hy4 : 0 ≤ y ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hy0.le _
    have hT2 : √N * lm * logb 2 (N + mu + 2) ≤ 2 * (a + 1) * 3600 * y ^ ((4 : ℝ) / 5) := by
      have hlm' : lm ≤ 2 * m := by linarith
      have hlg : logb 2 (N + mu + 2) ≤ (a + 1) * m := by nlinarith
      have hlg0 : 0 ≤ logb 2 (N + mu + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      calc √N * lm * logb 2 (N + mu + 2) ≤ y ^ ((1 : ℝ) / 4) * (2 * m) * ((a + 1) * m) := by
            apply mul_le_mul (mul_le_mul hsqN hlm' (by linarith) hy4) hlg hlg0
            positivity
        _ = 2 * (a + 1) * (y ^ ((1 : ℝ) / 4) * m ^ 2) := by ring
        _ ≤ 2 * (a + 1) * (y ^ ((1 : ℝ) / 4) * (3600 * y ^ ((1 : ℝ) / 5))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm2 hy4) (by positivity)
        _ = 2 * (a + 1) * 3600 * (y ^ ((1 : ℝ) / 4) * y ^ ((1 : ℝ) / 5)) := by ring
        _ ≤ 2 * (a + 1) * 3600 * y ^ ((4 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    have h7 : 2 * (a + 1) * 3600 * y ^ ((4 : ℝ) / 5) ≤ 2 * (a + 1) * 3600 * (3 * E) :=
      mul_le_mul_of_nonneg_left hE1 (by positivity)
    nlinarith

lemma log_bound {y : ℝ} (hy : 1 ≤ y) : logb 2 (y + 2) ≤ 8 * y ^ ((4 : ℝ) / 5) := by
  have h1 := logb_le_rpow (z := y + 2) (ε := 4 / 5) (by linarith) (by norm_num)
  have h2 : (y + 2) ^ ((4 : ℝ) / 5) ≤ 3 * y ^ ((4 : ℝ) / 5) := by
    calc (y + 2) ^ ((4 : ℝ) / 5) ≤ (3 * y) ^ ((4 : ℝ) / 5) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = 3 ^ ((4 : ℝ) / 5) * y ^ ((4 : ℝ) / 5) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 3 * y ^ ((4 : ℝ) / 5) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
          calc (3 : ℝ) ^ ((4 : ℝ) / 5) ≤ 3 ^ (1 : ℝ) := rpow_le_of_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
  have e : 2 * (y + 2) ^ ((4 : ℝ) / 5) / (4 / 5) = 5 / 2 * (y + 2) ^ ((4 : ℝ) / 5) := by ring
  have : 0 ≤ y ^ ((4 : ℝ) / 5) := Real.rpow_nonneg (by linarith) _
  linarith

lemma logb_two_lam (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ logb 2 (2 * (k : ℝ)) ∧ logb 2 (2 * (k : ℝ)) ≤ k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · rw [← logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  · have h : (2 * (k : ℝ)) ≤ (2 : ℝ) ^ (k : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast two_mul_le_two_pow k hk
    have := logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) h
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this

/-- The constant of `TWParamsM`. -/
noncomputable def Kp (c0 : ℝ) : ℝ := (3 * c0 + c0 * √(1 + logb 2 c0)) + 30000 * (logb 2 (c0 + 1) + 2) + 100

lemma Kp_ge (c0 : ℝ) (hc0 : 1 ≤ c0) :
    3 * c0 + c0 * √(1 + logb 2 c0) + 30000 * (logb 2 (c0 + 1) + 2) + 13 ≤ Kp c0 ∧ 0 < Kp c0 := by
  have hca : 0 ≤ logb 2 (c0 + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have : 0 ≤ c0 * √(1 + logb 2 c0) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  unfold Kp; constructor <;> nlinarith

/-- The common part of both bounds, for a numerator `Num` of `E`. -/
lemma common (c0 : ℝ) (hc0 : 1 ≤ c0) (S N : ℕ) (L Bw s d β μ' : ℝ) (hS : 1 ≤ S) (hSN : S ≤ N)
    (hL : 0 ≤ L) (hBwL : Bw ≤ max L 1) (hμ0 : 0 ≤ μ') (hμ : μ' ≤ c0 * ((N : ℝ) + L + 1))
    (hs : (N : ℝ) + L ≤ s) (hd : 1 ≤ d)
    (hdD : d ≤ c0 * max (max ((N : ℝ) ^ ((4 : ℝ) / 5)) (L ^ ((3 : ℝ) / 4))) (max Bw 1))
    (hβD : β ≤ c0 * max (max ((N : ℝ) ^ ((4 : ℝ) / 5)) (L ^ ((3 : ℝ) / 4))) (max Bw 1))
    (Num : ℝ) (hNum : (N : ℝ) + L ≤ Num) (hsNum : s ≤ c0 * Num) (hNl : (N : ℝ) * lam S ≤ Num) :
    β + s / √(logb 2 (2 + s / d)) ≤ Kp c0 * (Num / √(ellWr S L (max Bw 1)) + 1) ∧
      logb 2 ((N : ℝ) + L + 2) ≤ Kp c0 * (Num / √(ellWr S L (max Bw 1)) + 1) ∧
      (N : ℝ) / logb 2 ((N : ℝ) + 2) + √(N : ℝ) * (lam S : ℝ) * logb 2 ((N : ℝ) + μ' + 2) ≤
        Kp c0 * (Num / √(ellWr S L (max Bw 1)) + 1) ∧
      ((N : ℝ) + L) ^ ((4 : ℝ) / 5) ≤ 3 * (Num / √(ellWr S L (max Bw 1))) ∧
      0 < √(ellWr S L (max Bw 1)) ∧
      (((N : ℝ) + L) ≤ (S : ℝ) ^ 5 → ellWr S L (max Bw 1) ≤ ell S) := by
  obtain ⟨hK, hK0⟩ := Kp_ge c0 hc0
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hSN' : (S : ℝ) ≤ N := by exact_mod_cast hSN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  obtain ⟨B', hB'⟩ : ∃ B', B' = max Bw 1 := ⟨_, rfl⟩
  rw [← hB'] at hdD hβD ⊢
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (S : ℝ) + L := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (N : ℝ) + L := ⟨_, rfl⟩
  rw [← hy] at hμ hs hNum ⊢
  have hx1 : 1 ≤ x := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hxy : x ≤ y := by linarith
  have hB1 : 1 ≤ B' := hB' ▸ le_max_right _ _
  have hBy : B' ≤ y := hB' ▸ max_le (hBwL.trans (max_le (by linarith) hy1)) hy1
  have hℓ : ellWr S L B' = logb 2 (2 + x / max B' (x ^ ((4 : ℝ) / 5))) := by
    unfold ellWr; rw [hx]
  obtain ⟨r, hr⟩ : ∃ r, r = x / max B' (x ^ ((4 : ℝ) / 5)) := ⟨_, rfl⟩
  rw [← hr] at hℓ
  have hx45 : 0 < x ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos (by linarith) _
  have hM : 0 < max B' (x ^ ((4 : ℝ) / 5)) := lt_of_lt_of_le hx45 (le_max_right _ _)
  have hr0 : 0 ≤ r := hr ▸ div_nonneg (by linarith) hM.le
  have hrx : r ≤ x ^ ((1 : ℝ) / 5) := by
    rw [hr]
    calc x / max B' (x ^ ((4 : ℝ) / 5)) ≤ x / x ^ ((4 : ℝ) / 5) :=
          div_le_div_of_nonneg_left (by linarith) hx45 (le_max_right _ _)
      _ = x ^ ((1 : ℝ) / 5) := by
          rw [div_eq_iff hx45.ne', ← Real.rpow_add (by linarith)]; norm_num
  have hr5 : r ≤ y ^ ((1 : ℝ) / 5) :=
    hrx.trans (Real.rpow_le_rpow (by linarith) hxy (by norm_num))
  have hrB : r * B' ≤ y := by
    have : r ≤ x / B' := hr ▸ div_le_div_of_nonneg_left (by linarith) (by linarith) (le_max_left _ _)
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hDD : max (max ((N : ℝ) ^ ((4 : ℝ) / 5)) (L ^ ((3 : ℝ) / 4))) B' ≤
      max (y ^ ((4 : ℝ) / 5)) B' := by
    refine max_le (max_le ?_ ?_) (le_max_right _ _)
    · exact (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_left _ _)
      calc L ^ ((3 : ℝ) / 4) ≤ y ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hL (by linarith) (by norm_num)
        _ ≤ y ^ ((4 : ℝ) / 5) := rpow_le_of_le hy1 (by norm_num)
  have hdD' : d ≤ c0 * max (y ^ ((4 : ℝ) / 5)) B' :=
    hdD.trans (mul_le_mul_of_nonneg_left hDD (by linarith))
  have hβD' : β ≤ c0 * max (y ^ ((4 : ℝ) / 5)) B' :=
    hβD.trans (mul_le_mul_of_nonneg_left hDD (by linarith))
  have hℓ1 : 1 ≤ ellWr S L B' := hℓ ▸ one_le_logb_two_add hr0
  have hsqℓ : 0 < √(ellWr S L B') := Real.sqrt_pos.mpr (by linarith)
  have hlam1 : (1 : ℝ) ≤ lam S := by exact_mod_cast one_le_lam S
  have hlamN : (lam S : ℝ) ≤ logb 2 ((N : ℝ) + 2) + 1 := by
    have h1 : (lam S : ℝ) ≤ ell S := by exact_mod_cast lam_le_ell S
    have h2 := ell_le S
    have h3 : logb 2 ((S : ℝ) + 2) ≤ logb 2 ((N : ℝ) + 2) :=
      logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    linarith
  have hlog := log_bound hy1
  have hℓN : y ≤ (N : ℝ) ^ 2 → ellWr S L B' ≤ logb 2 ((N : ℝ) + 2) := by
    intro hyN
    rw [hℓ]
    refine logb_le_logb_of_le (by norm_num) (by linarith) ?_
    have : y ^ ((1 : ℝ) / 5) ≤ N := by
      calc y ^ ((1 : ℝ) / 5) ≤ ((N : ℝ) ^ 2) ^ ((1 : ℝ) / 5) :=
            Real.rpow_le_rpow hy0.le hyN (by norm_num)
        _ = (N : ℝ) ^ ((2 : ℝ) / 5) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ (N : ℝ) ^ (1 : ℝ) := rpow_le_of_le hN1 (by norm_num)
        _ = N := Real.rpow_one _
    linarith
  obtain ⟨h1, h2, -⟩ := core c0 hc0 y Num (ellWr S L B') r B' s d β hy1 hNum hr0 hℓ hB1 hBy
    hr5 hrB hsNum hs hd hdD' hβD'
  set E := Num / √(ellWr S L B') with hE
  have hE0 : 0 ≤ E := div_nonneg (by linarith) hsqℓ.le
  have hc := cnt_bound c0 hc0 N y (lam S) μ' E hN1 (by linarith) hlam1 hlamN
    hμ0 hμ h2 (fun hyN => by
      have hl := hℓN hyN
      have hl1 : 0 < √(logb 2 ((N : ℝ) + 2)) := Real.sqrt_pos.mpr (by
        have := one_le_logb_two_add (r := (N : ℝ)) (by linarith); rw [add_comm] at this; linarith)
      calc (N : ℝ) * lam S / √(logb 2 ((N : ℝ) + 2)) ≤ Num / √(logb 2 ((N : ℝ) + 2)) :=
            div_le_div_of_nonneg_right hNl hl1.le
        _ ≤ E := div_le_div_of_nonneg_left (by linarith) hsqℓ (Real.sqrt_le_sqrt hl))
  have hK1 : 0 ≤ 3 * c0 + c0 * √(1 + logb 2 c0) :=
    add_nonneg (by linarith) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hca : 0 ≤ logb 2 (c0 + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hc0s : 0 ≤ c0 * √(1 + logb 2 c0) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hKE : ∀ A : ℝ, A ≤ Kp c0 → A * E ≤ Kp c0 * (E + 1) := by
    intro A hAK
    calc A * E ≤ Kp c0 * E := mul_le_mul_of_nonneg_right hAK hE0
      _ ≤ Kp c0 * (E + 1) := by linarith
  refine ⟨?_, ?_, ?_, h2, hsqℓ, ?_⟩
  · exact h1.trans (hKE _ (by linarith))
  · have : logb 2 (y + 2) ≤ 24 * E := by linarith
    have h3 := hKE 24 (by linarith)
    show logb 2 (y + 2) ≤ _
    linarith
  · exact hc.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · intro hyS
    rw [hℓ]
    refine le_trans (logb_le_logb_of_le (by norm_num) (by linarith) ?_) (logb_le_ell S)
    have : y ^ ((1 : ℝ) / 5) ≤ S := by
      calc y ^ ((1 : ℝ) / 5) ≤ ((S : ℝ) ^ 5) ^ ((1 : ℝ) / 5) :=
            Real.rpow_le_rpow hy0.le hyS (by norm_num)
        _ = S := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    linarith

/-- `τ̂(S) ≤ 12 E` for the first bound. -/
lemma tau_bound (S : ℕ) (hS : 1 ≤ S) (L ℓ : ℝ) (hL : 0 ≤ L) (hsq : 0 < √ℓ)
    (h45 : ((S : ℝ) + L) ^ ((4 : ℝ) / 5) ≤ 3 * (((S : ℝ) * (lam S : ℝ) ^ 2 + L) / √ℓ))
    (hell : ((S : ℝ) + L) ≤ (S : ℝ) ^ 5 → ℓ ≤ ell S) :
    tauHat S ≤ 12 * (((S : ℝ) * (lam S : ℝ) ^ 2 + L) / √ℓ) := by
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hell1 : (1 : ℝ) ≤ ell S := by exact_mod_cast (Nat.clog_pos (by norm_num) (by omega) : 1 ≤ ell S)
  have hE0 : 0 ≤ ((S : ℝ) * (lam S : ℝ) ^ 2 + L) / √ℓ := div_nonneg (by positivity) hsq.le
  unfold tauHat
  rcases le_or_gt ((S : ℝ) + L) ((S : ℝ) ^ 5) with hc | hc
  · have hsell : 0 < √(ell S : ℝ) := Real.sqrt_pos.mpr (by linarith)
    calc (S : ℝ) * (lam S : ℝ) ^ 2 / √(ell S : ℝ) ≤ (S : ℝ) * (lam S : ℝ) ^ 2 / √ℓ :=
          div_le_div_of_nonneg_left (by positivity) hsq (Real.sqrt_le_sqrt (hell hc))
      _ ≤ ((S : ℝ) * (lam S : ℝ) ^ 2 + L) / √ℓ := div_le_div_of_nonneg_right (by linarith) hsq.le
      _ ≤ _ := by linarith
  · have hs1 : 1 ≤ √(ell S : ℝ) := by rw [Real.one_le_sqrt]; exact hell1
    have hlam2 : (lam S : ℝ) ≤ 2 * S := by
      have h1 : lam S ≤ S + 1 := (lam_le_ell S).trans (ell_le_succ S)
      have : (lam S : ℝ) ≤ S + 1 := by exact_mod_cast h1
      linarith
    have h4 : (S : ℝ) ^ 4 ≤ ((S : ℝ) + L) ^ ((4 : ℝ) / 5) := by
      calc (S : ℝ) ^ 4 = ((S : ℝ) ^ 5) ^ ((4 : ℝ) / 5) := by
            conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            norm_num
        _ ≤ ((S : ℝ) + L) ^ ((4 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) hc.le (by norm_num)
    have h5 : (S : ℝ) * (lam S : ℝ) ^ 2 ≤ 4 * (S : ℝ) ^ 4 := by
      have : (lam S : ℝ) ^ 2 ≤ (2 * S) ^ 2 := pow_le_pow_left₀ (by positivity) hlam2 2
      have h3 : (S : ℝ) ^ 3 ≤ (S : ℝ) ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      nlinarith
    calc (S : ℝ) * (lam S : ℝ) ^ 2 / √(ell S : ℝ) ≤ (S : ℝ) * (lam S : ℝ) ^ 2 :=
          div_le_self (by positivity) hs1
      _ ≤ _ := by linarith

theorem twParams : TWParamsM := by
  intro c0 hc0
  obtain ⟨hK, hK0⟩ := Kp_ge c0 hc0
  refine ⟨Kp c0, hK0, ?_⟩
  intro S N L Bw s d β μ' hS hSN hNc hL hBw0 hBwL hμ0 hμ hs hd hβ0 hdD hβD
  refine ⟨fun hNS hsS => ?_, fun hsN => ?_⟩
  · subst hNS
    have hlam1 : (1 : ℝ) ≤ lam N := by exact_mod_cast one_le_lam N
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hS
    have hl2 : (lam N : ℝ) ≤ (lam N : ℝ) ^ 2 := by nlinarith
    have hNl0 : (N : ℝ) * lam N ≤ (N : ℝ) * (lam N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hl2 (by linarith)
    have hNl1 : (N : ℝ) ≤ (N : ℝ) * lam N := by nlinarith
    have hNum : (N : ℝ) + L ≤ (N : ℝ) * (lam N : ℝ) ^ 2 + L := by linarith
    have hNl : (N : ℝ) * lam N ≤ (N : ℝ) * (lam N : ℝ) ^ 2 + L := by linarith
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ :=
      common c0 hc0 N N L Bw s d β μ' hS le_rfl hL hBwL hμ0 hμ hs hd hdD hβD _ hNum hsS hNl
    have hτ := tau_bound N hS L _ hL c5 c4 c6
    have hE0 : 0 ≤ ((N : ℝ) * (lam N : ℝ) ^ 2 + L) / √(ellWr N L (max Bw 1)) :=
      div_nonneg (by positivity) c5.le
    refine ⟨c1, c2, c3, ?_⟩
    show tauHat N ≤ Kp c0 * (((N : ℝ) * (lam N : ℝ) ^ 2 + L) / √(ellWr N L (max Bw 1)) + 1)
    have hca : 0 ≤ logb 2 (c0 + 1) := Real.logb_nonneg (by norm_num) (by linarith)
    have hc0s : 0 ≤ c0 * √(1 + logb 2 c0) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    calc tauHat N ≤ 12 * (((N : ℝ) * (lam N : ℝ) ^ 2 + L) / √(ellWr N L (max Bw 1))) := hτ
      _ ≤ Kp c0 * (((N : ℝ) * (lam N : ℝ) ^ 2 + L) / √(ellWr N L (max Bw 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) hE0
      _ ≤ _ := by linarith
  · obtain ⟨h1, h2⟩ := logb_two_lam (lam S) (one_le_lam S)
    have hlam1 : (1 : ℝ) ≤ lam S := by exact_mod_cast one_le_lam S
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_trans hS hSN)
    have hdiv : (N : ℝ) * lam S ≤ (N : ℝ) * (lam S : ℝ) ^ 2 / logb 2 (2 * (lam S : ℝ)) := by
      rw [le_div_iff₀ (by linarith)]
      have : (N : ℝ) * lam S * logb 2 (2 * (lam S : ℝ)) ≤ (N : ℝ) * lam S * lam S :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith
    have hNl : (N : ℝ) * lam S ≤ (N : ℝ) * (lam S : ℝ) ^ 2 / logb 2 (2 * (lam S : ℝ)) + L := by
      linarith
    have hNum : (N : ℝ) + L ≤ (N : ℝ) * (lam S : ℝ) ^ 2 / logb 2 (2 * (lam S : ℝ)) + L := by
      nlinarith
    obtain ⟨c1, c2, c3, -⟩ :=
      common c0 hc0 S N L Bw s d β μ' hS hSN hL hBwL hμ0 hμ hs hd hdD hβD _ hNum hsN hNl
    exact ⟨c1, c2, c3⟩

end TWParamsProof

open TWParamsProof in
theorem twBlockCountM : TWBlockCountM := fun L Bw hL hB hBL => blockCount L Bw hL hB hBL

theorem twParamsM : TWParamsM := TWParamsProof.twParams

end PaperII.Batch5

#print axioms PaperII.Batch5.twBlockCountM
#print axioms PaperII.Batch5.twParamsM
