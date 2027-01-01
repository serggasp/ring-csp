module

public import RingCSP.UnifSeg.SegBits
public import RingCSP.Rcsp.SqrtPhi
public import RingCSP.Rcsp.AmpSArith

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

private lemma SArithParts_two_mul_le_pow (n : ℕ) (h : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have := ih hk
      rw [pow_succ]
      omega

private lemma SArithParts_logb_le (l0 : ℕ) (hl0 : 1 ≤ l0) :
    Real.logb 2 (2 * (l0 : ℝ)) ≤ l0 := by
  have h1 : (2 * (l0 : ℝ)) ≤ (2 : ℝ) ^ (l0 : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast SArithParts_two_mul_le_pow l0 hl0
  have hpos : (0 : ℝ) < 2 * (l0 : ℝ) := by
    have : (1 : ℝ) ≤ l0 := by exact_mod_cast hl0
    linarith
  calc Real.logb 2 (2 * (l0 : ℝ)) ≤ Real.logb 2 ((2 : ℝ) ^ (l0 : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos h1
    _ = l0 := by rw [Real.logb_rpow (by norm_num) (by norm_num)]

private lemma SArithParts_logb_nonneg (m : ℕ) (hm : 1 ≤ m) : 0 ≤ Real.logb 2 (2 * (m : ℝ)) := by
  apply Real.logb_nonneg (by norm_num)
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- **A02.** -/
theorem WampS_le (g lam l0 c₀ : ℕ) (hlam : 1 ≤ lam) (hl0 : 1 ≤ l0) :
    WampS g lam l0 c₀ ≤ Wamp g lam c₀ + qCl c₀ l0 * (g : ℝ) ^ 4 * lam := by
  have hl : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hl0' : (0 : ℝ) < (l0 : ℝ) := by
    have : (1 : ℝ) ≤ l0 := by exact_mod_cast hl0
    linarith
  have hlog : Real.logb 2 (2 * (lam : ℝ)) ≤ phi (lam : ℝ) := logb_two_mul_le_phi hl
  have hc : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  have hg : (0 : ℝ) ≤ (g : ℝ) ^ 4 / 4 := by positivity
  have hkey : (g : ℝ) ^ 4 / 4 * (c₀ * Real.logb 2 (2 * (lam : ℝ))) ≤
      (g : ℝ) ^ 4 / 4 * c₀ * phi lam := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hc) hg
  have heq : (g : ℝ) ^ 4 / 4 * (2 * lam * c₀ * Real.logb 2 (2 * (l0 : ℝ)) / l0) =
      qCl c₀ l0 * (g : ℝ) ^ 4 * lam := by
    unfold qCl
    field_simp
    ring
  unfold WampS ExW Wamp
  rw [mul_add, heq]
  linarith

theorem qCl_nonneg (c₀ l0 : ℕ) : 0 ≤ qCl c₀ l0 := by
  unfold qCl
  rcases Nat.eq_zero_or_pos l0 with rfl | h
  · simp
  · have := SArithParts_logb_nonneg l0 h
    positivity

theorem qCl_le (c₀ l0 : ℕ) (hl0 : 1 ≤ l0) : qCl c₀ l0 ≤ c₀ / 2 := by
  unfold qCl
  have hl0' : (0 : ℝ) < (l0 : ℝ) := by
    have : (1 : ℝ) ≤ l0 := by exact_mod_cast hl0
    linarith
  have h := SArithParts_logb_le l0 hl0
  have hc : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left h hc]

theorem count_le (c₀ g lam l0 n : ℕ) (hlam : 1 ≤ lam) (hl0 : 1 ≤ l0)
    (hn : n ≤ (2 * segLen lam l0) ^ c₀) :
    (n : ℝ) ^ (nSeg lam (segLen lam l0) * Fintype.card (Grid.Rect g)) ≤
      (2 : ℝ) ^ (qCl c₀ l0 * (g : ℝ) ^ 4 * lam + c₀ * (g : ℝ) ^ 4 * phi lam) := by
  set μ := segLen lam l0 with hμ
  set s := nSeg lam μ with hs
  set k := Fintype.card (Grid.Rect g) with hk
  have hμ1 : 1 ≤ μ := segLen_pos lam l0
  have hkR : (k : ℝ) ≤ (g : ℝ) ^ 4 / 4 := Grid.card_rect_le
  set L := Real.logb 2 (2 * (μ : ℝ)) with hL
  have hL0 : 0 ≤ L := SArithParts_logb_nonneg μ hμ1
  have hc : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  have hl : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hφ : (0 : ℝ) ≤ phi (lam : ℝ) := phi_nonneg (by linarith)
  have hq := qCl_nonneg c₀ l0
  -- n ≤ 2^{c₀ L}
  have hpos : (0 : ℝ) < 2 * (μ : ℝ) := by
    have : (1 : ℝ) ≤ μ := by exact_mod_cast hμ1
    linarith
  have hn1 : (n : ℝ) ≤ (2 : ℝ) ^ (L * c₀) := by
    have hn' : (n : ℝ) ≤ (2 * (μ : ℝ)) ^ c₀ := by
      have := (Nat.cast_le (α := ℝ)).mpr hn
      push_cast at this
      exact this
    have key : (2 * (μ : ℝ)) ^ c₀ = (2 : ℝ) ^ (L * c₀) := by
      rw [hL, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hpos,
        Real.rpow_natCast]
    rw [← key]; exact hn'
  have hpow : (n : ℝ) ^ (s * k) ≤ (2 : ℝ) ^ (L * c₀ * ((s : ℝ) * k)) := by
    calc (n : ℝ) ^ (s * k) ≤ ((2 : ℝ) ^ (L * c₀)) ^ (s * k) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hn1 _
      _ = (2 : ℝ) ^ (L * c₀ * ((s : ℝ) * k)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          push_cast
          ring_nf
  refine le_trans hpow (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hLc : 0 ≤ L * c₀ := mul_nonneg hL0 hc
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hsk : L * c₀ * ((s : ℝ) * k) ≤ L * c₀ * ((s : ℝ) * ((g : ℝ) ^ 4 / 4)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkR hs0) hLc
  have hg4 : (0 : ℝ) ≤ (g : ℝ) ^ 4 := by positivity
  rcases le_total lam l0 with h | h
  · -- one segment, μ = λ
    have hs1 : s = 1 := nSeg_segLen_eq_one h
    have hμl : μ = lam := by rw [hμ]; unfold segLen; omega
    have hLφ : L ≤ phi (lam : ℝ) := by
      rw [hL, hμl]; exact logb_two_mul_le_phi hl
    rw [hs1] at hsk ⊢
    push_cast at hsk ⊢
    have h2 : L * c₀ * (1 * ((g : ℝ) ^ 4 / 4)) ≤ c₀ * (g : ℝ) ^ 4 * phi lam := by
      have := mul_le_mul_of_nonneg_left hLφ (mul_nonneg hc hg4)
      nlinarith [mul_nonneg (mul_nonneg hc hg4) hL0]
    nlinarith [mul_nonneg (mul_nonneg hq hg4) (show (0 : ℝ) ≤ lam by linarith),
      mul_nonneg (mul_nonneg hc hg4) hφ]
  · -- μ = λ₀, s λ₀ ≤ 2λ
    have hsl := nSeg_segLen_le hl0 h
    rw [← hμ, ← hs] at hsl
    have hμl : μ = l0 := by rw [hμ]; unfold segLen; omega
    have hl0' : (0 : ℝ) < (l0 : ℝ) := by
      have : (1 : ℝ) ≤ l0 := by exact_mod_cast hl0
      linarith
    have hqeq : qCl c₀ l0 * (g : ℝ) ^ 4 * lam * l0 = L * c₀ * ((g : ℝ) ^ 4 / 4) * (2 * lam) := by
      unfold qCl
      rw [hL, hμl]
      field_simp
      ring
    have h3 : L * c₀ * ((s : ℝ) * ((g : ℝ) ^ 4 / 4)) ≤ qCl c₀ l0 * (g : ℝ) ^ 4 * lam := by
      have hA : 0 ≤ L * c₀ * ((g : ℝ) ^ 4 / 4) := by positivity
      have := mul_le_mul_of_nonneg_left hsl hA
      have h4 : L * c₀ * ((s : ℝ) * ((g : ℝ) ^ 4 / 4)) * l0 ≤
          qCl c₀ l0 * (g : ℝ) ^ 4 * lam * l0 := by
        rw [hqeq]; nlinarith
      exact le_of_mul_le_mul_right h4 hl0'
    nlinarith [mul_nonneg (mul_nonneg hc hg4) hφ]

end RingCSP.UnifSeg
