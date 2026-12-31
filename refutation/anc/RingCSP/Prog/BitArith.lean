module

public import RingCSP.Prog.BitDefs
public import RingCSP.Group2

@[expose] public section

namespace RingCSP.Prog.Bit

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg

private theorem p6_card (s D : ℕ) : KK s D = (D + 1) ^ s := by
  simp only [KK, Exps, Fintype.card_fun, Fintype.card_fin]

private theorem p6_clog_le (W : ℕ) : Nat.clog 2 (W + 1) ≤ W + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

private theorem p6_genN_le {L : ℝ} {m s W : ℕ} (hL0 : 0 ≤ L) (hmL : (m : ℝ) ≤ L) (hL1 : 1 ≤ L)
    (hW : 1 ≤ W) (hs : 1 ≤ s) :
    ((⌊L⌋₊ + m * (W + s * Nat.clog 2 (W + 1)) + 2 : ℕ) : ℝ) + 1 ≤ ((L + W + 2) ^ s) ^ 4 := by
  have hfl : ((⌊L⌋₊ : ℕ) : ℝ) ≤ L := Nat.floor_le hL0
  have hc : ((Nat.clog 2 (W + 1) : ℕ) : ℝ) ≤ (W : ℝ) + 1 := by
    have := p6_clog_le W
    exact_mod_cast this
  have hW1 : (1 : ℝ) ≤ W := Nat.one_le_cast.mpr hW
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hY4 : (4 : ℝ) ≤ L + W + 2 := by linarith
  have h2s : (s : ℝ) ≤ 2 ^ s := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hst : (s : ℝ) ≤ (L + W + 2) ^ s :=
    le_trans h2s (pow_le_pow_left₀ (by norm_num) (by linarith) s)
  have hYt : (L + W + 2) ≤ (L + W + 2) ^ s := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ L + W + 2 by linarith) hs
    simpa using this
  generalize ht : (L + W + 2) ^ s = t at hst hYt ⊢
  have ht4 : 4 ≤ t := le_trans hY4 hYt
  have hWY : (W : ℝ) + 1 ≤ L + W + 2 := by linarith
  have hmY : (m : ℝ) ≤ L + W + 2 := by linarith
  have hsc : (s : ℝ) * (Nat.clog 2 (W + 1) : ℝ) ≤ s * ((W : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hc hs0
  have hsWY : (s : ℝ) * ((W : ℝ) + 1) ≤ t * (L + W + 2) :=
    mul_le_mul hst hWY (by linarith) (by linarith)
  have hinner : (W : ℝ) + s * (Nat.clog 2 (W + 1) : ℝ) ≤ (L + W + 2) + t * (L + W + 2) := by
    linarith
  have hprod : (m : ℝ) * ((W : ℝ) + s * (Nat.clog 2 (W + 1) : ℝ)) ≤
      (L + W + 2) * ((L + W + 2) + t * (L + W + 2)) :=
    mul_le_mul hmY hinner (by positivity) (by linarith)
  have e1 : (L + W + 2) * (L + W + 2) ≤ t * t := mul_le_mul hYt hYt (by linarith) (by linarith)
  have e2 : t * ((L + W + 2) * (L + W + 2)) ≤ t * (t * t) :=
    mul_le_mul_of_nonneg_left e1 (by linarith)
  have f1 : 4 * (t * t) ≤ t * (t * t) := mul_le_mul_of_nonneg_right ht4 (by positivity)
  have f2 : 4 * (t * t * t) ≤ t * (t * t * t) := mul_le_mul_of_nonneg_right ht4 (by positivity)
  push_cast
  nlinarith [hprod, hfl, e1, e2, f1, f2, hYt, ht4]

private theorem p6_core (len bl K G t P : ℝ) (ht : 4 ≤ t) (hK1 : 1 ≤ K) (hK2 : K ≤ t * t)
    (hbl : bl ≤ 3 * (K * K)) (_hbl0 : 0 ≤ bl) (hlen0 : 0 ≤ len) (hlen : len ≤ P) (hP1 : 1 ≤ P)
    (hG0 : 0 ≤ G) (hG : G ≤ t ^ 4) :
    (1 + len * bl) * G ^ 2 ≤ P * t ^ 14 := by
  have hK0 : 0 ≤ K := by linarith
  have hK3 : 1 ≤ 3 * (K * K) := by nlinarith
  have h1 : len * bl ≤ len * (3 * (K * K)) := mul_le_mul_of_nonneg_left hbl hlen0
  have h2 : 1 + len ≤ 2 * P := by linarith
  have h3 : 3 * (K * K) * (1 + len) ≤ 3 * (K * K) * (2 * P) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hlb : 1 + len * bl ≤ 6 * P * (K * K) := by nlinarith
  have hK4 : K * K ≤ (t * t) * (t * t) := mul_le_mul hK2 hK2 hK0 (by linarith)
  have hP0 : 0 ≤ P := by linarith
  have hA : 1 + len * bl ≤ 6 * P * ((t * t) * (t * t)) := by
    have : 6 * P * (K * K) ≤ 6 * P * ((t * t) * (t * t)) :=
      mul_le_mul_of_nonneg_left hK4 (by linarith)
    linarith
  have hG2 : G ^ 2 ≤ (t ^ 4) ^ 2 := pow_le_pow_left₀ hG0 hG 2
  have h4 : (1 + len * bl) * G ^ 2 ≤ (6 * P * ((t * t) * (t * t))) * (t ^ 4) ^ 2 :=
    mul_le_mul hA hG2 (sq_nonneg G) (mul_nonneg (mul_nonneg (by norm_num) hP0) (by positivity))
  have h6 : 6 ≤ t ^ 2 := by nlinarith
  have h7 : P * t ^ 12 * 6 ≤ P * t ^ 12 * t ^ 2 :=
    mul_le_mul_of_nonneg_left h6 (mul_nonneg hP0 (by positivity))
  have h8 : (6 * P * ((t * t) * (t * t))) * (t ^ 4) ^ 2 = 6 * (P * t ^ 12) := by ring
  calc (1 + len * bl) * G ^ 2 ≤ (6 * P * ((t * t) * (t * t))) * (t ^ 4) ^ 2 := h4
    _ = 6 * (P * t ^ 12) := h8
    _ ≤ P * t ^ 14 := by nlinarith [h7]

theorem bit_arith {S : Shape} (hS : S.Reduced) {s W : ℕ} (hs : 1 ≤ s) (hW : 1 ≤ W) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (len : ℕ)
    (hlen : (len : ℝ) ≤
      (2 : ℝ) ^ (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)))) :
    (1 + len * bl s (S.m * W)) * (genN S s W + 1 : ℝ) ^ 2 ≤
      (2 : ℝ) ^ (max c₀ 14 * S.totalWidth /
          Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) *
        (S.totalWidth + W + 2) ^ (max c₀ 14 * s) := by
  have hm1 : (1 : ℝ) ≤ S.m := Nat.one_le_cast.mpr hS.1
  have hcw : ∀ c, (1 : ℝ) ≤ S.cwidth c := fun c =>
    le_trans (Nat.one_le_cast.mpr (Finset.card_pos.mpr (hS.2.1 c)))
      (RingCSP.Group2.card_scope_le_cwidth S hS c)
  have hmL : (S.m : ℝ) ≤ S.totalWidth := by
    show (S.m : ℝ) ≤ ∑ c, S.cwidth c
    calc (S.m : ℝ) = ∑ _c : Fin S.m, (1 : ℝ) := by simp
      _ ≤ ∑ c, S.cwidth c := Finset.sum_le_sum fun c _ => hcw c
  have hL1 : (1 : ℝ) ≤ S.totalWidth := le_trans hm1 hmL
  have hL0 : (0 : ℝ) ≤ S.totalWidth := by linarith
  have hW1 : (1 : ℝ) ≤ W := Nat.one_le_cast.mpr hW
  have hW0 : (0 : ℝ) ≤ W := by linarith
  have hm0 : (0 : ℝ) ≤ S.m := by linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hY4 : (4 : ℝ) ≤ S.totalWidth + W + 2 := by linarith
  have hmY : (S.m : ℝ) ≤ S.totalWidth + W + 2 := by linarith
  have hmW : (S.m : ℝ) * W + 1 ≤ (S.totalWidth + W + 2) * (S.totalWidth + W + 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hmL hW0]
  have hYt : (S.totalWidth + W + 2 : ℝ) ≤ (S.totalWidth + W + 2) ^ s := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ S.totalWidth + W + 2 by linarith) hs
    simpa using this
  have ht4 : (4 : ℝ) ≤ (S.totalWidth + W + 2) ^ s := le_trans hY4 hYt
  have hG := p6_genN_le hL0 hmL hL1 hW hs
  have hG0 : (0 : ℝ) ≤ ((genN S s W : ℕ) : ℝ) + 1 := by positivity
  have hKdef : ((KK s (S.m * W) : ℕ) : ℝ) = ((S.m : ℝ) * W + 1) ^ s := by
    rw [p6_card]; simp
  have hblR : ((bl s (S.m * W) : ℕ) : ℝ) =
      ((KK s (S.m * W) : ℕ) : ℝ) * (2 * ((KK s (S.m * W) : ℕ) : ℝ) + 1) := by
    simp only [bl, sb, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hK1 : (1 : ℝ) ≤ ((KK s (S.m * W) : ℕ) : ℝ) := by
    rw [hKdef]; exact one_le_pow₀ (by nlinarith [mul_nonneg hm0 hW0])
  have hK2 : ((KK s (S.m * W) : ℕ) : ℝ) ≤
      (S.totalWidth + W + 2) ^ s * (S.totalWidth + W + 2) ^ s := by
    rw [hKdef, ← mul_pow]
    exact pow_le_pow_left₀ (by nlinarith [mul_nonneg hm0 hW0]) hmW s
  have hbl : ((bl s (S.m * W) : ℕ) : ℝ) ≤
      3 * (((KK s (S.m * W) : ℕ) : ℝ) * ((KK s (S.m * W) : ℕ) : ℝ)) := by
    rw [hblR]; nlinarith [hK1]
  have hbl0 : (0 : ℝ) ≤ ((bl s (S.m * W) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlen0 : (0 : ℝ) ≤ len := Nat.cast_nonneg _
  have hX0 : 0 ≤ c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) :=
    div_nonneg (mul_nonneg hc₀.le hL0) (Real.sqrt_nonneg _)
  have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^
      (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) :=
    Real.one_le_rpow (by norm_num) hX0
  have hXc : c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) ≤
      max c₀ 14 * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0)
      (Real.sqrt_nonneg _)
  have hP : (2 : ℝ) ^
      (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) ≤
      (2 : ℝ) ^ (max c₀ 14 * S.totalWidth /
        Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hXc
  have hYs : (S.totalWidth + W + 2) ^ (14 * s) ≤
      (S.totalWidth + W + 2) ^ (max c₀ 14 * (s : ℝ)) := by
    have h : (S.totalWidth + W + 2) ^ ((14 * s : ℕ) : ℝ) ≤
        (S.totalWidth + W + 2) ^ (max c₀ 14 * (s : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by push_cast; exact mul_le_mul_of_nonneg_right (le_max_right c₀ 14) hs0)
    rwa [Real.rpow_natCast] at h
  have hYt14 : (S.totalWidth + W + 2) ^ (14 * s) = ((S.totalWidth + W + 2) ^ s) ^ 14 := by
    rw [← pow_mul, Nat.mul_comm]
  have hcore := p6_core _ _ _ _ _ _ ht4 hK1 hK2 hbl hbl0 hlen0 hlen hP1 hG0 hG
  refine le_trans hcore ?_
  rw [← hYt14]
  exact le_trans (mul_le_mul_of_nonneg_right hP (pow_nonneg (by linarith) _))
    (mul_le_mul_of_nonneg_left hYs (Real.rpow_nonneg (by norm_num) _))

end RingCSP.Prog.Bit
