module

public import RingCSP.UnifSeg.SegDefs
public import RingCSP.Rcsp.SqrtParams2

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

private theorem SEhat_sqrt2 : (1.41 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.42 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private theorem SEhat_r : (0.7 : ℝ) ≤ 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 ≤ 0.71 := by
  obtain ⟨h1, h2⟩ := SEhat_sqrt2
  have hpos : (0:ℝ) < Real.sqrt 2 := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

private theorem SEhat_rr : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num

private theorem SEhat_zeta (j : ℕ) : zeta j = (1 / 2 : ℝ) ^ j / 32 := by
  unfold zeta
  rw [one_div_pow, pow_add]
  field_simp
  norm_num

private theorem SEhat_rpow (j : ℕ) :
    (2:ℝ) ^ (1 - (j : ℝ) / 2) = 2 * (1 / Real.sqrt 2) ^ j := by
  have h1 : (2:ℝ) ^ ((j:ℝ) / 2) = (Real.sqrt 2) ^ j := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [Real.rpow_sub (by norm_num), Real.rpow_one, h1, one_div_pow]
  ring

private theorem SEhat_K_ge (x0 j : ℕ) (hx : 24 ≤ x0) : 4 ^ j * 2 ^ 24 ≤ Khat x0 j := by
  rw [Khat_eq]
  have h2 : j < 2 ^ j := Nat.lt_two_pow_self
  have h3 := kk_lower x0 j
  have h4 : 24 * 2 ^ j ≤ x0 * 2 ^ j := Nat.mul_le_mul_right _ hx
  have h1 : 2 * j + 24 ≤ kk x0 j := by nlinarith
  calc 4 ^ j * 2 ^ 24 = 2 ^ (2 * j + 24) := by
        rw [pow_add, pow_mul]; norm_num
    _ ≤ 2 ^ (kk x0 j) := Nat.pow_le_pow_right (by norm_num) h1

private theorem SEhat_qC_eq (c₀ x0 i : ℕ) :
    qC c₀ x0 i = (c₀ : ℝ) * ((2 * x0 + i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * x0 + i + 1) := by
  unfold qC qCl lam0
  have h : (2 : ℝ) * ((2 ^ (2 * x0 + i) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * x0 + i + 1) := by
    push_cast; ring
  rw [h, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private theorem SEhat_qC_nonneg (c₀ x0 i : ℕ) : 0 ≤ qC c₀ x0 i := by
  rw [SEhat_qC_eq]; positivity

private theorem SEhat_nat (x : ℕ) (hx : 24 ≤ x) : 3000 * x * (2 * x + 1) ≤ 2 ^ (2 * x + 1) := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    have e : 2 ^ (2 * (x + 1) + 1) = 4 * 2 ^ (2 * x + 1) := by
      rw [show 2 * (x + 1) + 1 = (2 * x + 1) + 2 by ring, pow_add]; ring
    rw [e]
    nlinarith

private theorem SEhat_qC_le (c₀ x0 i : ℕ) (hx : x1S c₀ ≤ x0) :
    qC c₀ x0 i * 3000 * 2 ^ i ≤ (i + 1 : ℝ) := by
  have h24 : 24 ≤ x0 := le_trans (le_max_left _ _) hx
  have hc : c₀ + 1 ≤ x0 := le_trans (le_max_right _ _) hx
  have hN := SEhat_nat x0 h24
  have hn : 3000 * c₀ * (2 * x0 + i + 1) ≤ (i + 1) * 2 ^ (2 * x0 + 1) := by
    have h1 : 2 * x0 + i + 1 ≤ (2 * x0 + 1) * (i + 1) := by nlinarith
    calc 3000 * c₀ * (2 * x0 + i + 1) ≤ 3000 * x0 * ((2 * x0 + 1) * (i + 1)) := by
          gcongr; omega
      _ = (3000 * x0 * (2 * x0 + 1)) * (i + 1) := by ring
      _ ≤ 2 ^ (2 * x0 + 1) * (i + 1) := Nat.mul_le_mul_right _ hN
      _ = (i + 1) * 2 ^ (2 * x0 + 1) := by ring
  have hr : (3000 : ℝ) * c₀ * ((2 * x0 + i + 1 : ℕ) : ℝ) ≤ (i + 1) * (2:ℝ) ^ (2 * x0 + 1) := by
    exact_mod_cast hn
  rw [SEhat_qC_eq]
  have hp : (0:ℝ) < (2 : ℝ) ^ (2 * x0 + i + 1) := by positivity
  have e : (2 : ℝ) ^ (2 * x0 + i + 1) = (2:ℝ) ^ (2 * x0 + 1) * 2 ^ i := by
    rw [← pow_add]; ring_nf
  have hi : (0:ℝ) < 2 ^ i := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hp, e]
  nlinarith

/-- **A01.** -/
theorem ehatS_pos (c₀ x0 j : ℕ) : 0 < ehatS c₀ x0 j := by
  induction j with
  | zero => norm_num [ehatS]
  | succ j ih =>
    simp only [ehatS]
    have hz := zeta_pos j
    have hq := SEhat_qC_nonneg c₀ x0 j
    have hr : (0:ℝ) < 1 / Real.sqrt 2 := by
      have := (SEhat_r).1; linarith
    have hc : 0 < 1 / Real.sqrt 2 + 8 * zeta j + qC c₀ x0 j := by linarith
    have h4 : 0 ≤ 4 / (Khat x0 j : ℝ) := by positivity
    have := mul_pos hc ih
    linarith

private theorem SEhat_inv (c₀ x0 : ℕ) (hx : x1S c₀ ≤ x0) (j : ℕ) :
    ehatS c₀ x0 j ≤ (1 / Real.sqrt 2) ^ j *
      (2 - 29 / 20 * (1 / 2 : ℝ) ^ j - 1 / 100 * ((j : ℝ) + 3) * (1 / Real.sqrt 2) ^ j) := by
  have h24 : 24 ≤ x0 := le_trans (le_max_left _ _) hx
  induction j with
  | zero => norm_num [ehatS]
  | succ j ih =>
    simp only [ehatS]
    obtain ⟨hr1, hr2⟩ := SEhat_r
    set r := 1 / Real.sqrt 2 with hrdef
    set R := r ^ j with hRdef
    set H := (1 / 2 : ℝ) ^ j with hHdef
    have hRR : R * R = H := by
      rw [hRdef, hHdef, ← mul_pow, hrdef, SEhat_rr]
    have hR0 : 0 ≤ R := by positivity
    have hH0 : 0 ≤ H := by positivity
    have hR1 : R ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hz := SEhat_zeta j
    have hq0 := SEhat_qC_nonneg c₀ x0 j
    have hqb := SEhat_qC_le c₀ x0 j hx
    have h2j : (2:ℝ) ^ j * H = 1 := by rw [hHdef, ← mul_pow]; norm_num
    have hq : 3000 * qC c₀ x0 j ≤ ((j : ℝ) + 1) * H := by
      have := mul_le_mul_of_nonneg_right hqb hH0
      calc 3000 * qC c₀ x0 j = qC c₀ x0 j * 3000 * (2 ^ j * H) := by rw [h2j]; ring
        _ = qC c₀ x0 j * 3000 * 2 ^ j * H := by ring
        _ ≤ _ := this
    have hK := SEhat_K_ge x0 j h24
    have hKr : (4:ℝ) ^ j * 2 ^ 24 ≤ (Khat x0 j : ℝ) := by exact_mod_cast hK
    have hKpos : (0:ℝ) < (Khat x0 j : ℝ) := by
      have : (0:ℝ) < 4 ^ j * 2 ^ 24 := by positivity
      linarith
    have hxy4 : 1 ≤ R * H * 4 ^ j := by
      have e : (r * (1 / 2) * 4) ^ j = R * H * 4 ^ j := by
        rw [mul_pow, mul_pow]
      rw [← e]
      apply one_le_pow₀
      linarith
    have hkey : 4 / (Khat x0 j : ℝ) ≤ R * H * (4 / 2 ^ 24) := by
      rw [div_le_iff₀ hKpos]
      have h5 : R * H * (4 ^ j * 2 ^ 24) ≤ R * H * (Khat x0 j : ℝ) :=
        mul_le_mul_of_nonneg_left hKr (by positivity)
      linarith
    set F := R * (2 - 29 / 20 * H - 1 / 100 * ((j : ℝ) + 3) * R) with hF
    set e := ehatS c₀ x0 j
    have he0 : 0 ≤ e := (ehatS_pos c₀ x0 j).le
    have hF2 : F ≤ 2 * R := by
      rw [hF]; linarith [mul_nonneg hR0 hH0, mul_nonneg (mul_nonneg hR0 hR0)
        (show (0:ℝ) ≤ (j:ℝ) + 3 by positivity)]
    have hc : 0 ≤ r + 8 * zeta j + qC c₀ x0 j := by have := zeta_pos j; linarith
    have hmul : (r + 8 * zeta j + qC c₀ x0 j) * e ≤ (r + 8 * zeta j + qC c₀ x0 j) * F :=
      mul_le_mul_of_nonneg_left ih hc
    -- the pieces
    have hA : 8 * zeta j * F ≤ R * H / 2 := by
      rw [hz]; have := mul_le_mul_of_nonneg_left hF2 hH0; linarith
    have hB : qC c₀ x0 j * F ≤ 2 * qC c₀ x0 j := by
      have := mul_le_mul_of_nonneg_left hF2 hq0
      have := mul_le_of_le_one_right hq0 hR1
      linarith
    have hrR : 7 / 10 * (R * H) ≤ r * (R * H) :=
      mul_le_mul_of_nonneg_right (by norm_num at hr1 ⊢; linarith) (mul_nonneg hR0 hH0)
    have hjr : 1 / 1000 * (((j:ℝ) + 1) * H) ≤ r * H / 100 * (((j:ℝ) + 3) * (1 - r) - r) := by
      have hj0 : (0:ℝ) ≤ j := by positivity
      have h1 : 0.29 * ((j:ℝ) + 3) - 0.71 ≤ ((j:ℝ) + 3) * (1 - r) - r := by nlinarith
      have h2 : 0 ≤ 0.29 * ((j:ℝ) + 3) - 0.71 := by linarith
      have h3 : 0.7 * H ≤ r * H := mul_le_mul_of_nonneg_right hr1 hH0
      have h4 : 0.7 * H * (0.29 * ((j:ℝ) + 3) - 0.71) ≤ r * H * (((j:ℝ) + 3) * (1 - r) - r) :=
        mul_le_mul h3 h1 h2 (by nlinarith)
      norm_num at h4 ⊢
      linarith [mul_nonneg hH0 hj0]
    have hgoal : R * r * (2 - 29 / 20 * (H * (1 / 2)) - 1 / 100 * ((j:ℝ) + 1 + 3) * (R * r)) =
        r * F + r * (R * H) * (29 / 40) + r * H / 100 * (((j:ℝ) + 3) * (1 - r) - r) := by
      rw [hF]
      linear_combination (r / 100 * (((j:ℝ) + 3) - ((j:ℝ) + 4) * r)) * hRR
    rw [pow_succ, pow_succ, ← hRdef, ← hHdef, Nat.cast_succ, hgoal]
    have hzK : (0:ℝ) ≤ 4 / (Khat x0 j : ℝ) := by positivity
    generalize 4 / (Khat x0 j : ℝ) = K at hkey hzK ⊢
    generalize qC c₀ x0 j = q at *
    generalize zeta j = z at *
    clear_value e F H R r
    linarith only [hmul, hA, hB, hkey, hq, hjr, hrR, mul_nonneg hR0 hH0]

theorem ehatS_le_one (c₀ x0 j : ℕ) (hx : x1S c₀ ≤ x0) : ehatS c₀ x0 j ≤ 1 := by
  have h24 : 24 ≤ x0 := le_trans (le_max_left _ _) hx
  induction j with
  | zero => norm_num [ehatS]
  | succ j ih =>
    simp only [ehatS]
    have hpos := ehatS_pos c₀ x0 j
    obtain ⟨hr1, hr2⟩ := SEhat_r
    have hz1 := zeta_le j
    have hz0 := zeta_pos j
    have hq0 := SEhat_qC_nonneg c₀ x0 j
    have hqb := SEhat_qC_le c₀ x0 j hx
    have hq1 : qC c₀ x0 j * 3000 ≤ 1 := by
      have hj : ((j:ℝ) + 1) ≤ 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
      have hp : (0:ℝ) < 2 ^ j := by positivity
      have : qC c₀ x0 j * 3000 * 2 ^ j ≤ 1 * 2 ^ j := by linarith
      exact le_of_mul_le_mul_right this hp
    have hK := SEhat_K_ge x0 j h24
    have hKr : (4:ℝ) ^ j * 2 ^ 24 ≤ (Khat x0 j : ℝ) := by exact_mod_cast hK
    have hKpos : (0:ℝ) < (Khat x0 j : ℝ) := by
      have : (0:ℝ) < 4 ^ j * 2 ^ 24 := by positivity
      linarith
    have h4 : 4 / (Khat x0 j : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ hKpos]
      have : (1:ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have hc : 0 ≤ 1 / Real.sqrt 2 + 8 * zeta j + qC c₀ x0 j := by linarith
    have h5 : (1 / Real.sqrt 2 + 8 * zeta j + qC c₀ x0 j) * ehatS c₀ x0 j ≤
        (1 / Real.sqrt 2 + 8 * zeta j + qC c₀ x0 j) * 1 :=
      mul_le_mul_of_nonneg_left ih hc
    rw [mul_one] at h5
    linarith

theorem ehatS_le (c₀ x0 j : ℕ) (hx : x1S c₀ ≤ x0) :
    ehatS c₀ x0 j ≤ (2 : ℝ) ^ (1 - (j : ℝ) / 2) := by
  rw [SEhat_rpow]
  have h := SEhat_inv c₀ x0 hx j
  have hx0 : 0 ≤ (1 / Real.sqrt 2) ^ j := by positivity
  have hy0 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
  have hj : (0:ℝ) ≤ (j:ℝ) + 3 := by positivity
  nlinarith [mul_nonneg hx0 hy0, mul_nonneg (mul_nonneg hx0 hx0) hj]

theorem ehatS_sq (c₀ x0 j : ℕ) (hx : x1S c₀ ≤ x0) : ehatS c₀ x0 j ^ 2 * 2 ^ j ≤ 4 := by
  have h := ehatS_le c₀ x0 j hx
  have hab : (2:ℝ) ^ (1 - (j:ℝ) / 2) * (2:ℝ) ^ ((j:ℝ) / 2) = 2 := by
    rw [← Real.rpow_add (by norm_num), show 1 - (j:ℝ) / 2 + (j:ℝ) / 2 = 1 by ring, Real.rpow_one]
  have hb0 : (0:ℝ) < (2:ℝ) ^ ((j:ℝ) / 2) := by positivity
  have hb2 : ((2:ℝ) ^ ((j:ℝ) / 2)) ^ 2 = 2 ^ j := by
    rw [← Real.rpow_natCast ((2:ℝ) ^ ((j:ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
      show ((j:ℝ) / 2) * ((2:ℕ):ℝ) = ((j:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]
  have h1 : ehatS c₀ x0 j * (2:ℝ) ^ ((j:ℝ) / 2) ≤ 2 := by
    have := mul_le_mul_of_nonneg_right h hb0.le
    linarith [hab]
  have h2 : (ehatS c₀ x0 j * (2:ℝ) ^ ((j:ℝ) / 2)) ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (ehatS_pos c₀ x0 j).le hb0.le) h1 2
  rw [mul_pow, hb2] at h2
  calc ehatS c₀ x0 j ^ 2 * 2 ^ j ≤ 2 ^ 2 := h2
    _ = 4 := by norm_num

end RingCSP.UnifSeg
