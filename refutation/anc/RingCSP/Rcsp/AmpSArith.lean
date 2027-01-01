module

public import RingCSP.Rcsp.SqrtDefs
public import RingCSP.Rcsp.SqrtPhi
public import RingCSP.Rcsp.SqrtWidths

@[expose] public section

namespace RingCSP.Rcsp

private lemma ampS_sqrt2_ge : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

private lemma ampS_g4_div_sqrt2_le (g : ℝ) :
    g ^ 4 / Real.sqrt 2 ≤ 3 / 4 * g ^ 4 := by
  have h4 : 0 ≤ g ^ 4 := by positivity
  rw [div_le_iff₀ (by linarith [ampS_sqrt2_ge])]
  nlinarith [mul_nonneg h4 (show (0 : ℝ) ≤ 3 / 4 * Real.sqrt 2 - 1 by linarith [ampS_sqrt2_ge])]

private lemma ampS_ceil_max (x : ℝ) (hx : 0 ≤ x) :
    ((max 1 ⌈x⌉₊ : ℕ) : ℝ) ≤ 1 + x ∧ (1 : ℝ) ≤ ((max 1 ⌈x⌉₊ : ℕ) : ℝ) := by
  have hc : ((⌈x⌉₊ : ℕ) : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  rw [Nat.cast_max, Nat.cast_one]
  exact ⟨max_le (by linarith) (by linarith), le_max_left _ _⟩

private lemma ampS_pow4 (y z w : ℝ) :
    (2 : ℝ) * (2 : ℝ) ^ y * ((2 : ℝ) ^ z * (2 : ℝ) ^ w) = (2 : ℝ) ^ (1 + y + z + w) := by
  rw [Real.rpow_add (show (0 : ℝ) < 2 by norm_num), Real.rpow_add (show (0 : ℝ) < 2 by norm_num),
    Real.rpow_add (show (0 : ℝ) < 2 by norm_num), Real.rpow_one]
  ring

/-- `n ≤ (2λ)^{c₀} ≤ 2^{φ(λ) c₀}`. -/
private lemma ampS_n_le (c₀ lam n : ℕ) (hlam : 1 ≤ lam) (hn : n ≤ (2 * lam) ^ c₀) :
    (n : ℝ) ≤ (2 : ℝ) ^ (phi (lam : ℝ) * c₀) := by
  have hl : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hpos : (0 : ℝ) < 2 * (lam : ℝ) := by linarith
  have hn' : (n : ℝ) ≤ (2 * (lam : ℝ)) ^ c₀ := by
    have := (Nat.cast_le (α := ℝ)).mpr hn
    push_cast at this
    exact this
  have key : (2 * (lam : ℝ)) ^ c₀ = (2 : ℝ) ^ (Real.logb 2 (2 * (lam : ℝ)) * c₀) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hpos,
      Real.rpow_natCast]
  have hlog : Real.logb 2 (2 * (lam : ℝ)) ≤ phi (lam : ℝ) := logb_two_mul_le_phi hl
  have hc : (0 : ℝ) ≤ (c₀ : ℝ) := Nat.cast_nonneg _
  calc (n : ℝ) ≤ (2 * (lam : ℝ)) ^ c₀ := hn'
    _ = (2 : ℝ) ^ (Real.logb 2 (2 * (lam : ℝ)) * c₀) := key
    _ ≤ (2 : ℝ) ^ (phi (lam : ℝ) * c₀) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hlog hc)

/-- `n^{|Rect|} ≤ 2^{c₀ φ(λ) g⁴/4}`. -/
private lemma ampS_card_pow (c₀ lam n k g : ℕ) (hlam : 1 ≤ lam) (hn : n ≤ (2 * lam) ^ c₀)
    (hk : (k : ℝ) ≤ (g : ℝ) ^ 4 / 4) :
    (n : ℝ) ^ k ≤ (2 : ℝ) ^ (phi (lam : ℝ) * c₀ * ((g : ℝ) ^ 4 / 4)) := by
  have h1 := ampS_n_le c₀ lam n hlam hn
  have hφ : (0 : ℝ) ≤ phi (lam : ℝ) := phi_nonneg (Nat.cast_nonneg _)
  have hc : (0 : ℝ) ≤ phi (lam : ℝ) * c₀ := mul_nonneg hφ (Nat.cast_nonneg _)
  calc (n : ℝ) ^ k ≤ ((2 : ℝ) ^ (phi (lam : ℝ) * c₀)) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 k
    _ = (2 : ℝ) ^ ((phi (lam : ℝ) * c₀) * k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ (phi (lam : ℝ) * c₀ * ((g : ℝ) ^ 4 / 4)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hk hc)

private lemma ampS_tC_pos (W P : ℝ) (g K : ℕ) (ζ : ℝ) (t : ℕ) : 1 ≤ tC W P g K ζ t := by
  unfold tC
  exact Nat.le_add_left 1 _

/-- The cost of one `costS` term, in real form. -/
private lemma ampS_costS_succ (K : ℕ) (e D : ℝ) (lam' tM : ℕ) (he : 0 ≤ e) (hD : 0 ≤ D)
    (ht : 1 ≤ tM) :
    ((costS K e D lam' tM : ℕ) : ℝ) + 1 ≤
      2 * (2 : ℝ) ^ (e * (K : ℝ) ^ 2 * (lam' : ℝ) + D * phi (lam' : ℝ)) * ((tM : ℝ) + 2) := by
  have hφ : (0 : ℝ) ≤ phi (lam' : ℝ) := phi_nonneg (Nat.cast_nonneg _)
  have hZ0 : 0 ≤ e * (K : ℝ) ^ 2 * (lam' : ℝ) + D * phi (lam' : ℝ) :=
    add_nonneg (mul_nonneg (mul_nonneg he (by positivity)) (Nat.cast_nonneg _))
      (mul_nonneg hD hφ)
  have hF : ((⌊(2 : ℝ) ^ (e * (K : ℝ) ^ 2 * (lam' : ℝ) + D * phi (lam' : ℝ))⌋₊ : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (e * (K : ℝ) ^ 2 * (lam' : ℝ) + D * phi (lam' : ℝ)) :=
    Nat.floor_le (by positivity)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (e * (K : ℝ) ^ 2 * (lam' : ℝ) + D * phi (lam' : ℝ)) :=
    Real.one_le_rpow (by norm_num) hZ0
  have ht' : (1 : ℝ) ≤ (tM : ℝ) := by exact_mod_cast ht
  have hcast : ((costS K e D lam' tM : ℕ) : ℝ) =
      ((⌊(2 : ℝ) ^ (e * (K : ℝ) ^ 2 * (lam' : ℝ) + D * phi (lam' : ℝ))⌋₊ : ℕ) : ℝ)
        * ((tM : ℝ) + 2) + 2 := by
    unfold costS
    push_cast
    ring
  rw [hcast]
  nlinarith [mul_le_mul_of_nonneg_right hF (show (0 : ℝ) ≤ (tM : ℝ) + 2 by positivity),
    mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (tM : ℝ) + 2 by positivity)]

/-- The line-pair cost bound `T + 2 ≤ 2^{a+2} G`. -/
private lemma ampS_tC_le (W P : ℝ) (g K : ℕ) (ζ : ℝ) (t : ℕ) (hg : 1 ≤ g)
    (ha : 0 ≤ (W + 3 * ζ * g * P) / (K : ℝ) ^ 2) :
    ((tC W P g K ζ t : ℕ) : ℝ) + 2 ≤
      (2 : ℝ) ^ ((W + 3 * ζ * g * P) / (K : ℝ) ^ 2 + 2) * ((g : ℝ) * ((t : ℝ) + 1) + 2) := by
  have hF1 : ((⌈(2 : ℝ) ^ ((W + 3 * ζ * g * P) / (K : ℝ) ^ 2)⌉₊ : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ ((W + 3 * ζ * g * P) / (K : ℝ) ^ 2) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((W + 3 * ζ * g * P) / (K : ℝ) ^ 2) :=
    Real.one_le_rpow (by norm_num) ha
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hG3 : (3 : ℝ) ≤ (g : ℝ) * ((t : ℝ) + 1) + 2 := by nlinarith
  have hcast : ((tC W P g K ζ t : ℕ) : ℝ) =
      ((⌈(2 : ℝ) ^ ((W + 3 * ζ * g * P) / (K : ℝ) ^ 2)⌉₊ : ℕ) : ℝ)
        * ((g : ℝ) * ((t : ℝ) + 1) + 2) + 1 := by
    unfold tC
    push_cast
    ring
  have hpow : (2 : ℝ) ^ ((W + 3 * ζ * g * P) / (K : ℝ) ^ 2 + 2) =
      (2 : ℝ) ^ ((W + 3 * ζ * g * P) / (K : ℝ) ^ 2) * 4 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_two]
    norm_num
  rw [hcast, hpow]
  nlinarith [mul_le_mul_of_nonneg_right hF1 (show (0 : ℝ) ≤ (g : ℝ) * ((t : ℝ) + 1) + 2 by positivity),
    mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (g : ℝ) * ((t : ℝ) + 1) + 2 by positivity)]

/-- The core real inequality for the line-function cost. -/
private lemma ampS_G_real (g p q : ℝ) (hg : 1 ≤ g) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    g * (p * ((g + g ^ 3) * (3 * q + 8) + 2) + 1 + 1) + 2 ≤ 32 * g ^ 4 * p * q := by
  have hg3 : 1 ≤ g ^ 3 := one_le_pow₀ hg
  have hM : (g + g ^ 3) * (3 * q + 8) + 2 ≤ 24 * g ^ 3 * q := by
    have hgg : g ≤ g ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ g) (by linarith : (0 : ℝ) ≤ g - 1))
        (by linarith : (0 : ℝ) ≤ g + 1)]
    have h1 : g + g ^ 3 ≤ 2 * g ^ 3 := by linarith
    have h2 : 3 * q + 8 ≤ 11 * q := by linarith
    have h3 : (g + g ^ 3) * (3 * q + 8) ≤ (2 * g ^ 3) * (11 * q) :=
      mul_le_mul h1 h2 (by linarith) (by positivity)
    have h4 : 1 ≤ g ^ 3 * q := one_le_mul_of_one_le_of_one_le hg3 hq
    nlinarith
  have hpM : p * ((g + g ^ 3) * (3 * q + 8) + 2) ≤ p * (24 * g ^ 3 * q) :=
    mul_le_mul_of_nonneg_left hM (by linarith)
  have hgpq : g ≤ g ^ 4 * p * q := by
    have h1 : g ≤ g ^ 4 := by nlinarith
    have h2 : 1 ≤ p * q := one_le_mul_of_one_le_of_one_le hp hq
    have h3 : g ^ 4 ≤ g ^ 4 * (p * q) := le_mul_of_one_le_right (by positivity) h2
    nlinarith
  have h5 : g * (p * ((g + g ^ 3) * (3 * q + 8) + 2) + 1 + 1) + 2 ≤
      g * (p * (24 * g ^ 3 * q) + 2) + 2 := by
    have h5a : p * ((g + g ^ 3) * (3 * q + 8) + 2) + 1 + 1 ≤ p * (24 * g ^ 3 * q) + 2 := by
      linarith [hpM]
    have := mul_le_mul_of_nonneg_left h5a (by linarith : (0 : ℝ) ≤ g)
    linarith
  nlinarith

/-- `G ≤ 2^{5 + g⁴ + g³λ + c₀λ}`. -/
private lemma ampS_G_le (g lam c₀ : ℕ) (hg : 1 ≤ g) :
    (g : ℝ) * (((lineT g lam c₀ : ℕ) : ℝ) + 1) + 2 ≤
      (2 : ℝ) ^ ((5 : ℝ) + (g : ℝ) ^ 4 + (g : ℝ) ^ 3 * (lam : ℝ) + (c₀ : ℝ) * (lam : ℝ)) := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (g ^ 3 * lam) := one_le_pow₀ (by norm_num)
  have hq : (1 : ℝ) ≤ (2 : ℝ) ^ (c₀ * lam) := one_le_pow₀ (by norm_num)
  have hlt : ((lineT g lam c₀ : ℕ) : ℝ) =
      (2 : ℝ) ^ (g ^ 3 * lam) * (((g : ℝ) + (g : ℝ) ^ 3) * (3 * (2 : ℝ) ^ (c₀ * lam) + 8) + 2) + 1 := by
    unfold lineT
    push_cast
    ring
  have hg4 : (g : ℝ) ^ 4 ≤ (2 : ℝ) ^ ((g : ℝ) ^ 4) := by
    have h := Nat.lt_two_pow_self (n := g ^ 4)
    have h' : ((g ^ 4 : ℕ) : ℝ) ≤ ((2 ^ (g ^ 4) : ℕ) : ℝ) := by exact_mod_cast h.le
    have e1 : (2 : ℝ) ^ ((g : ℝ) ^ 4) = (2 : ℝ) ^ (g ^ 4) := by
      rw [← Real.rpow_natCast]
      norm_cast
    rw [e1]
    push_cast at h'
    exact h'
  have hexp : (2 : ℝ) ^ ((5 : ℝ) + (g : ℝ) ^ 4 + (g : ℝ) ^ 3 * (lam : ℝ) + (c₀ : ℝ) * (lam : ℝ)) =
      (2 : ℝ) ^ (5 : ℝ) * (2 : ℝ) ^ ((g : ℝ) ^ 4) * (2 : ℝ) ^ (g ^ 3 * lam) *
        (2 : ℝ) ^ (c₀ * lam) := by
    have e2 : (2 : ℝ) ^ ((g : ℝ) ^ 3 * (lam : ℝ)) = (2 : ℝ) ^ (g ^ 3 * lam) := by
      rw [← Real.rpow_natCast]
      norm_cast
    have e3 : (2 : ℝ) ^ ((c₀ : ℝ) * (lam : ℝ)) = (2 : ℝ) ^ (c₀ * lam) := by
      rw [← Real.rpow_natCast]
      norm_cast
    rw [Real.rpow_add (show (0 : ℝ) < 2 by norm_num), Real.rpow_add (show (0 : ℝ) < 2 by norm_num),
      Real.rpow_add (show (0 : ℝ) < 2 by norm_num), e2, e3]
  have h32 : (2 : ℝ) ^ (5 : ℝ) = 32 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hexp, h32, hlt]
  refine le_trans (ampS_G_real (g : ℝ) _ _ hg1 hp hq) ?_
  have hpq : 0 ≤ (2 : ℝ) ^ (g ^ 3 * lam) * (2 : ℝ) ^ (c₀ * lam) := by positivity
  have := mul_le_mul_of_nonneg_right hg4 hpq
  nlinarith

/-- The `φ` bound for `λ' ≤ (8 + D_P) g⁴ λ`. -/
private lemma ampS_phi_bound (DP g : ℕ) (lam l : ℝ) (hg : 1 ≤ g) (hlam : 1 ≤ lam) (hl1 : 1 ≤ l)
    (hl2 : l ≤ ((8 : ℝ) + DP) * (g : ℝ) ^ 4 * lam) :
    phi l ≤ 8 * (9 + (DP : ℝ)) ^ 2 * (g : ℝ) ^ 4 * phi lam := by
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hDP : (0 : ℝ) ≤ DP := Nat.cast_nonneg _
  have hφ0 : 0 ≤ phi lam := phi_nonneg (by linarith)
  have hg4 : (1 : ℝ) ≤ (g : ℝ) ^ 4 := one_le_pow₀ hgR
  have hc1 : (1 : ℝ) ≤ ((8 : ℝ) + DP) * (g : ℝ) ^ 4 := by nlinarith
  have h1 : phi l ≤ phi (((8 : ℝ) + DP) * (g : ℝ) ^ 4 * lam) := phi_mono hl1 hl2
  have h2 := phi_mul_le hc1 hlam
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have ha1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 + DP by positivity)
  have ha2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g by linarith)
  have hlc : Real.log (((8 : ℝ) + DP) * (g : ℝ) ^ 4) = Real.log (8 + DP) + 4 * Real.log g := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hlc0 : 0 ≤ Real.log (((8 : ℝ) + DP) * (g : ℝ) ^ 4) := Real.log_nonneg hc1
  have hlogc : Real.logb 2 (((8 : ℝ) + DP) * (g : ℝ) ^ 4) ≤ 2 * (7 + DP + 4 * g) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 7 + DP + 4 * g by linarith) (sub_nonneg.mpr hlog2.le)]
  have hsq : Real.sqrt (((8 : ℝ) + DP) * (g : ℝ) ^ 4) ≤ ((8 : ℝ) + DP) * (g : ℝ) ^ 2 := by
    calc Real.sqrt (((8 : ℝ) + DP) * (g : ℝ) ^ 4)
        ≤ Real.sqrt ((((8 : ℝ) + DP) * (g : ℝ) ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ ((8 : ℝ) + DP) * ((8 : ℝ) + DP - 1) by nlinarith)
              (show (0 : ℝ) ≤ (g : ℝ) ^ 4 by positivity)])
      _ = ((8 : ℝ) + DP) * (g : ℝ) ^ 2 := Real.sqrt_sq (by positivity)
  have hbnd : 1 + Real.logb 2 (((8 : ℝ) + DP) * (g : ℝ) ^ 4) ≤ 8 * (9 + DP) * g := by
    nlinarith [mul_nonneg hDP (show (0 : ℝ) ≤ (g : ℝ) - 1 by linarith)]
  have hlogb0 : 0 ≤ Real.logb 2 (((8 : ℝ) + DP) * (g : ℝ) ^ 4) := Real.logb_nonneg (by norm_num) hc1
  have h3 : Real.sqrt (((8 : ℝ) + DP) * (g : ℝ) ^ 4) * (1 + Real.logb 2 (((8 : ℝ) + DP) * (g : ℝ) ^ 4))
      ≤ (((8 : ℝ) + DP) * (g : ℝ) ^ 2) * (8 * (9 + DP) * g) :=
    mul_le_mul hsq hbnd (by linarith) (by positivity)
  have h4 : (((8 : ℝ) + DP) * (g : ℝ) ^ 2) * (8 * (9 + DP) * g) ≤ 8 * (9 + (DP : ℝ)) ^ 2 * (g : ℝ) ^ 4 := by
    have hk : ((8 : ℝ) + DP) * (9 + DP) ≤ (9 + DP) ^ 2 := by nlinarith
    have hg3 : (g : ℝ) ^ 3 ≤ (g : ℝ) ^ 4 := by nlinarith
    have hg3' : (0 : ℝ) ≤ (g : ℝ) ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hk hg3',
      mul_le_mul_of_nonneg_left hg3 (show (0 : ℝ) ≤ 8 * (9 + DP) ^ 2 by positivity)]
  calc phi l ≤ phi (((8 : ℝ) + DP) * (g : ℝ) ^ 4 * lam) := h1
    _ ≤ Real.sqrt (((8 : ℝ) + DP) * (g : ℝ) ^ 4) *
          (1 + Real.logb 2 (((8 : ℝ) + DP) * (g : ℝ) ^ 4)) * phi lam := h2
    _ ≤ 8 * (9 + (DP : ℝ)) ^ 2 * (g : ℝ) ^ 4 * phi lam := by
        refine mul_le_mul_of_nonneg_right ?_ hφ0
        exact le_trans h3 h4

private lemma ampS_WP_nonneg (DP g lam : ℕ) (ζ : ℝ) (hζ0 : 0 ≤ ζ) (hlam : 1 ≤ lam)
    (hφ0 : 0 ≤ phi (lam : ℝ)) :
    0 ≤ Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam := by
  unfold Wamp Pamp
  have hDP : (0 : ℝ) ≤ DP := Nat.cast_nonneg _
  have t1 : 0 ≤ ((g : ℝ) ^ 4 / Real.sqrt 2 + (g : ℝ) ^ 3) * (lam : ℝ) := by positivity
  have t2 : 0 ≤ (g : ℝ) ^ 4 / 4 * (DP : ℝ) * phi (lam : ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) hDP) hφ0
  have t3 : 0 ≤ 3 * ζ * (g : ℝ) * (2 * (g : ℝ) ^ 3 * (lam : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hζ0) (Nat.cast_nonneg _)) (by positivity)
  linarith

/-- `a := (W + 3ζgP)/K² ≤ N/K + (D_P/16) g⁴ φ(λ)`, with `N = g⁴λ`. -/
private lemma ampS_a_le (DP g K lam : ℕ) (ζ : ℝ) (hK2 : 2 ≤ K) (_hKg : K ≤ g) (hlam : 1 ≤ lam)
    (hg : 1 ≤ g) (hζ0 : 0 < ζ) (hζ : ζ ≤ 1 / 32) :
    (Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam) / (K : ℝ) ^ 2 ≤
      (g : ℝ) ^ 4 * lam / K + (DP : ℝ) / 16 * ((g : ℝ) ^ 4 * phi (lam : ℝ)) := by
  have hK2R : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hlR : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hDP : (0 : ℝ) ≤ DP := Nat.cast_nonneg _
  have hφ0 : (0 : ℝ) ≤ phi (lam : ℝ) := phi_nonneg (by linarith)
  have hK2pos : (0 : ℝ) < (K : ℝ) ^ 2 := by nlinarith
  have hg4 : (0 : ℝ) ≤ (g : ℝ) ^ 4 := by positivity
  have hN0 : (0 : ℝ) ≤ (g : ℝ) ^ 4 * lam := mul_nonneg hg4 (by linarith)
  have hX0 : (0 : ℝ) ≤ (g : ℝ) ^ 4 * phi (lam : ℝ) := mul_nonneg hg4 hφ0
  have hlam0 : (0 : ℝ) ≤ lam := by linarith
  have hr : (g : ℝ) ^ 4 / Real.sqrt 2 * lam ≤ 3 / 4 * (g : ℝ) ^ 4 * lam := by
    have := mul_le_mul_of_nonneg_right (ampS_g4_div_sqrt2_le (g : ℝ)) hlam0
    linarith
  have hg3 : (g : ℝ) ^ 3 * lam ≤ (g : ℝ) ^ 4 * lam :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hgR (by norm_num)) (by linarith)
  have hφ3 : phi (lam : ℝ) ≤ 3 * lam := phi_le_three_mul hlR
  have hWP : Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam ≤
      2 * ((g : ℝ) ^ 4 * lam) + (DP : ℝ) / 4 * ((g : ℝ) ^ 4 * phi (lam : ℝ)) := by
    unfold Wamp Pamp
    have h6 : 3 * ζ * (g : ℝ) * (2 * (g : ℝ) ^ 3 * lam) ≤ 1 / 4 * ((g : ℝ) ^ 4 * lam) := by
      nlinarith [mul_le_mul_of_nonneg_right hζ hN0]
    linarith
  rw [div_le_iff₀ hK2pos]
  have key : ((g : ℝ) ^ 4 * lam / K + (DP : ℝ) / 16 * ((g : ℝ) ^ 4 * phi (lam : ℝ))) * (K : ℝ) ^ 2
      = (K : ℝ) * ((g : ℝ) ^ 4 * lam) + (K : ℝ) ^ 2 * ((DP : ℝ) / 16 * ((g : ℝ) ^ 4 * phi (lam : ℝ))) := by
    have hKne : (K : ℝ) ≠ 0 := by positivity
    field_simp
  rw [key]
  nlinarith [mul_le_mul_of_nonneg_right hK2R hN0,
    mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ (K : ℝ) ^ 2 - 4 by nlinarith) hDP) hX0]

/-- The exponent count of `e K² λ' + D φ(λ')`. -/
private lemma ampS_Z_le (DP g K lam : ℕ) (e D ζ : ℝ) (hg : 1 ≤ g) (hK2 : 2 ≤ K) (hKg : K ≤ g)
    (hlam : 1 ≤ lam) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hD : 0 ≤ D) (hζ0 : 0 < ζ) (hζ : ζ ≤ 1 / 32)
    (hζg : 1 / (g : ℝ) ≤ ζ) :
    e * (K : ℝ) ^ 2 * ((lamC (Wamp g lam DP) (Pamp g lam) g K ζ : ℕ) : ℝ) +
        D * phi ((lamC (Wamp g lam DP) (Pamp g lam) g K ζ : ℕ) : ℝ) ≤
      e * (1 / Real.sqrt 2 + 7 * ζ) * ((g : ℝ) ^ 4 * (lam : ℝ)) +
        (DP : ℝ) / 4 * ((g : ℝ) ^ 4 * phi (lam : ℝ)) + (g : ℝ) ^ 4 +
        8 * (9 + (DP : ℝ)) ^ 2 * D * ((g : ℝ) ^ 4 * phi (lam : ℝ)) := by
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hK2R : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hKgR : (K : ℝ) ≤ g := by exact_mod_cast hKg
  have hlR : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hDP : (0 : ℝ) ≤ DP := Nat.cast_nonneg _
  have hφ1 : (1 : ℝ) ≤ phi (lam : ℝ) := one_le_phi hlR
  have hφ0 : (0 : ℝ) ≤ phi (lam : ℝ) := by linarith
  have hφ3 : phi (lam : ℝ) ≤ 3 * lam := phi_le_three_mul hlR
  have hg4 : (0 : ℝ) ≤ (g : ℝ) ^ 4 := by positivity
  have hgpos : (0 : ℝ) < g := by linarith
  have hlam0 : (0 : ℝ) ≤ lam := by linarith
  have hN0 : (0 : ℝ) ≤ (g : ℝ) ^ 4 * lam := mul_nonneg hg4 hlam0
  have hN1 : (1 : ℝ) ≤ (g : ℝ) ^ 4 * lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hgR) hlR
  have hX0 : (0 : ℝ) ≤ (g : ℝ) ^ 4 * phi (lam : ℝ) := mul_nonneg hg4 hφ0
  have hWP := ampS_WP_nonneg DP g lam ζ hζ0.le hlam hφ0
  have hK2pos : (0 : ℝ) < (K : ℝ) ^ 2 := by nlinarith
  have hx0 : 0 ≤ (Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam) / (K : ℝ) ^ 2 :=
    div_nonneg hWP hK2pos.le
  have hl_def : lamC (Wamp g lam DP) (Pamp g lam) g K ζ =
      max 1 ⌈(Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam) / (K : ℝ) ^ 2⌉₊ := rfl
  rw [hl_def]
  obtain ⟨hl1, hl2⟩ := ampS_ceil_max _ hx0
  generalize hl : ((max 1 ⌈(Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam) / (K : ℝ) ^ 2⌉₊ : ℕ) : ℝ) = l
    at hl1 hl2 ⊢
  generalize hx : (Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam) / (K : ℝ) ^ 2 = x at hl1 hx0
  have hxK : (K : ℝ) ^ 2 * x = Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam := by
    rw [← hx]
    field_simp
  -- bound on W + 3ζgP
  have hWbound : Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam ≤ (3 + (DP : ℝ)) * ((g : ℝ) ^ 4 * lam) := by
    unfold Wamp Pamp
    have s1 : (g : ℝ) ^ 4 / Real.sqrt 2 ≤ (g : ℝ) ^ 4 :=
      div_le_self hg4 (by linarith [ampS_sqrt2_ge])
    have e1 : (g : ℝ) ^ 4 / Real.sqrt 2 * lam ≤ (g : ℝ) ^ 4 * lam :=
      mul_le_mul_of_nonneg_right s1 hlam0
    have e2 : (g : ℝ) ^ 3 * lam ≤ (g : ℝ) ^ 4 * lam :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hgR (by norm_num)) hlam0
    have e3 : (g : ℝ) ^ 4 / 4 * DP * phi (lam : ℝ) ≤ (g : ℝ) ^ 4 / 4 * DP * (3 * lam) :=
      mul_le_mul_of_nonneg_left hφ3 (by positivity)
    have e4 : 3 * ζ * (g : ℝ) * (2 * (g : ℝ) ^ 3 * lam) ≤ 1 / 4 * ((g : ℝ) ^ 4 * lam) := by
      nlinarith [mul_le_mul_of_nonneg_right hζ hN0]
    have e5 : 0 ≤ (DP : ℝ) * ((g : ℝ) ^ 4 * lam) := mul_nonneg hDP hN0
    nlinarith
  have hK4 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hxN : x ≤ (3 + (DP : ℝ)) * ((g : ℝ) ^ 4 * lam) / 4 := by
    have : 4 * x ≤ (K : ℝ) ^ 2 * x := mul_le_mul_of_nonneg_right hK4 hx0
    rw [hxK] at this
    linarith
  have hl_le : l ≤ (8 + (DP : ℝ)) * (g : ℝ) ^ 4 * lam := by
    nlinarith [mul_nonneg hDP hN0]
  -- main estimate
  have t1 : e * (K : ℝ) ^ 2 * l ≤ e * (K : ℝ) ^ 2 * (1 + x) :=
    mul_le_mul_of_nonneg_left hl1 (mul_nonneg he0 (by positivity))
  have t3 : e * (K : ℝ) ^ 2 ≤ (g : ℝ) ^ 4 := by
    have hK2g : (K : ℝ) ^ 2 ≤ (g : ℝ) ^ 4 := by
      have h1 : (K : ℝ) ^ 2 ≤ (g : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hKgR 2
      have h2 : (g : ℝ) ^ 2 ≤ (g : ℝ) ^ 4 := pow_le_pow_right₀ hgR (by norm_num)
      linarith
    calc e * (K : ℝ) ^ 2 ≤ 1 * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (g : ℝ) ^ 4 := by linarith
  have hζg' : 1 ≤ ζ * g := by
    rw [div_le_iff₀ hgpos] at hζg
    linarith
  have e2' : (g : ℝ) ^ 3 * lam ≤ ζ * ((g : ℝ) ^ 4 * lam) := by
    have hg3l : (0 : ℝ) ≤ (g : ℝ) ^ 3 * lam := by positivity
    linarith [mul_le_mul_of_nonneg_left hζg' hg3l]
  have hW' : Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam ≤
      (1 / Real.sqrt 2 + 7 * ζ) * ((g : ℝ) ^ 4 * lam) + (DP : ℝ) / 4 * ((g : ℝ) ^ 4 * phi (lam : ℝ)) := by
    unfold Wamp Pamp
    have : (g : ℝ) ^ 4 / Real.sqrt 2 * lam = 1 / Real.sqrt 2 * ((g : ℝ) ^ 4 * lam) := by ring
    nlinarith
  have t4 : e * ((K : ℝ) ^ 2 * x) = e * (Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam) := by
    rw [hxK]
  have t5 : e * (Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam) ≤
      e * ((1 / Real.sqrt 2 + 7 * ζ) * ((g : ℝ) ^ 4 * lam) + (DP : ℝ) / 4 * ((g : ℝ) ^ 4 * phi (lam : ℝ))) :=
    mul_le_mul_of_nonneg_left hW' he0
  have t6 : e * ((DP : ℝ) / 4 * ((g : ℝ) ^ 4 * phi (lam : ℝ))) ≤ (DP : ℝ) / 4 * ((g : ℝ) ^ 4 * phi (lam : ℝ)) := by
    have := mul_le_mul_of_nonneg_right he1 (mul_nonneg (by positivity : (0 : ℝ) ≤ (DP : ℝ) / 4) hX0)
    linarith
  have t7 : D * phi l ≤ D * (8 * (9 + (DP : ℝ)) ^ 2 * (g : ℝ) ^ 4 * phi (lam : ℝ)) :=
    mul_le_mul_of_nonneg_left (ampS_phi_bound DP g lam l hg hlR hl2 hl_le) hD
  linarith [t1, t3, t4, t5, t6, t7]

private lemma ampS_main_step (A Q a b : ℝ) (hA : A ≤ (2 : ℝ) ^ a) (hQ1 : 1 ≤ Q)
    (hQ : Q ≤ (2 : ℝ) ^ b) (ha0 : 0 ≤ a) : 3 * (A * Q + 1) + 2 ≤ (2 : ℝ) ^ (3 + a + b) := by
  have hpa : (1 : ℝ) ≤ (2 : ℝ) ^ a := Real.one_le_rpow (by norm_num) ha0
  have h1 : A * Q ≤ (2 : ℝ) ^ a * Q := mul_le_mul_of_nonneg_right hA (by linarith)
  have h2 : Q ≤ (2 : ℝ) ^ a * Q := by nlinarith
  have h3 : 8 * (2 : ℝ) ^ a * Q ≤ 8 * (2 : ℝ) ^ a * (2 : ℝ) ^ b :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have h4 : (2 : ℝ) ^ (3 + a + b) = 8 * (2 : ℝ) ^ a * (2 : ℝ) ^ b := by
    rw [Real.rpow_add (show (0 : ℝ) < 2 by norm_num), Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h8]
  rw [h4]
  nlinarith

theorem amplifyS_arith (c₀ DP : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (K g lam n : ℕ) (e D ζ : ℝ),
    2 ≤ K → K ≤ g → 1 ≤ lam → 0 ≤ e → e ≤ 1 → 0 ≤ D → 0 < ζ → ζ ≤ 1 / 32 →
    1 / (g : ℝ) ≤ ζ → (c₀ : ℝ) ≤ (g : ℝ) ^ 4 / K → n ≤ (2 * lam) ^ c₀ →
    (3 * ((n : ℝ) ^ Fintype.card (Grid.Rect g) *
        ((costS K e D (lamC (Wamp g lam DP) (Pamp g lam) g K ζ)
          (tC (Wamp g lam DP) (Pamp g lam) g K ζ (lineT g lam c₀)) : ℕ) + 1) + 1) + 2) ≤
      (2 : ℝ) ^ (((1 / Real.sqrt 2 + 8 * ζ) * e + 4 / K) * (((g * g : ℕ) : ℝ)) ^ 2 * lam +
        C * (g : ℝ) ^ 4 * (D + 1) * phi lam) := by
  refine ⟨(c₀ : ℝ) + 9 * (9 + (DP : ℝ)) ^ 2 + 13, ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (9 + (DP : ℝ)) ^ 2 := sq_nonneg _
    linarith
  intro K g lam n e D ζ hK hKg hlam he0 he1 hD hζ0 hζ hζg hc₀ hn
  have hg1 : 1 ≤ g := by omega
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKgR : (K : ℝ) ≤ g := by exact_mod_cast hKg
  have hlR : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hKpos : (0 : ℝ) < K := by linarith
  have hlam0 : (0 : ℝ) ≤ lam := by linarith
  have hφ1 : (1 : ℝ) ≤ phi (lam : ℝ) := one_le_phi hlR
  have hφ0 : (0 : ℝ) ≤ phi (lam : ℝ) := by linarith
  have hDP : (0 : ℝ) ≤ DP := Nat.cast_nonneg _
  have hc0R : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  have hg4 : (0 : ℝ) ≤ (g : ℝ) ^ 4 := by positivity
  have hN0 : (0 : ℝ) ≤ (g : ℝ) ^ 4 * lam := mul_nonneg hg4 hlam0
  have hX0 : (0 : ℝ) ≤ (g : ℝ) ^ 4 * phi (lam : ℝ) := mul_nonneg hg4 hφ0
  have hX1 : (1 : ℝ) ≤ (g : ℝ) ^ 4 * phi (lam : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hgR) hφ1
  have hg4X : (g : ℝ) ^ 4 ≤ (g : ℝ) ^ 4 * phi (lam : ℝ) := le_mul_of_one_le_right hg4 hφ1
  have hsq : (((g * g : ℕ) : ℝ)) ^ 2 = (g : ℝ) ^ 4 := by
    push_cast
    ring
  rw [hsq]
  have hA := ampS_card_pow c₀ lam n (Fintype.card (Grid.Rect g)) g hlam hn Grid.card_rect_le
  have hWP := ampS_WP_nonneg DP g lam ζ hζ0.le hlam hφ0
  have hx0 : 0 ≤ (Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam) / (K : ℝ) ^ 2 :=
    div_nonneg hWP (by positivity)
  have hT1 := ampS_tC_pos (Wamp g lam DP) (Pamp g lam) g K ζ (lineT g lam c₀)
  have hQ := ampS_costS_succ K e D (lamC (Wamp g lam DP) (Pamp g lam) g K ζ)
    (tC (Wamp g lam DP) (Pamp g lam) g K ζ (lineT g lam c₀)) he0 hD hT1
  have hT := ampS_tC_le (Wamp g lam DP) (Pamp g lam) g K ζ (lineT g lam c₀) hg1 hx0
  have hG := ampS_G_le g lam c₀ hg1
  have hZ := ampS_Z_le DP g K lam e D ζ hg1 (by omega) hKg hlam he0 he1 hD hζ0 hζ hζg
  have ha := ampS_a_le DP g K lam ζ (by omega) hKg hlam hg1 hζ0 hζ
  have hc0' : (c₀ : ℝ) * lam ≤ (g : ℝ) ^ 4 * lam / K := by
    rw [le_div_iff₀ hKpos]
    rw [le_div_iff₀ hKpos] at hc₀
    linarith [mul_le_mul_of_nonneg_right hc₀ hlam0]
  have hg3 : (g : ℝ) ^ 3 * lam ≤ (g : ℝ) ^ 4 * lam / K := by
    rw [le_div_iff₀ hKpos]
    linarith [mul_le_mul_of_nonneg_left hKgR (show (0 : ℝ) ≤ (g : ℝ) ^ 3 * lam by positivity)]
  have hQβ : ((costS K e D (lamC (Wamp g lam DP) (Pamp g lam) g K ζ)
          (tC (Wamp g lam DP) (Pamp g lam) g K ζ (lineT g lam c₀)) : ℕ) : ℝ) + 1 ≤
      (2 : ℝ) ^ (1 + (e * (K : ℝ) ^ 2 * ((lamC (Wamp g lam DP) (Pamp g lam) g K ζ : ℕ) : ℝ) +
        D * phi ((lamC (Wamp g lam DP) (Pamp g lam) g K ζ : ℕ) : ℝ)) +
        ((Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam) / (K : ℝ) ^ 2 + 2) +
        ((5 : ℝ) + (g : ℝ) ^ 4 + (g : ℝ) ^ 3 * (lam : ℝ) + (c₀ : ℝ) * (lam : ℝ))) := by
    calc _ ≤ 2 * (2 : ℝ) ^ (e * (K : ℝ) ^ 2 * ((lamC (Wamp g lam DP) (Pamp g lam) g K ζ : ℕ) : ℝ) +
          D * phi ((lamC (Wamp g lam DP) (Pamp g lam) g K ζ : ℕ) : ℝ)) *
          ((((tC (Wamp g lam DP) (Pamp g lam) g K ζ (lineT g lam c₀)) : ℕ) : ℝ) + 2) := hQ
      _ ≤ 2 * (2 : ℝ) ^ (e * (K : ℝ) ^ 2 * ((lamC (Wamp g lam DP) (Pamp g lam) g K ζ : ℕ) : ℝ) +
          D * phi ((lamC (Wamp g lam DP) (Pamp g lam) g K ζ : ℕ) : ℝ)) *
          ((2 : ℝ) ^ ((Wamp g lam DP + 3 * ζ * (g : ℝ) * Pamp g lam) / (K : ℝ) ^ 2 + 2) *
            (2 : ℝ) ^ ((5 : ℝ) + (g : ℝ) ^ 4 + (g : ℝ) ^ 3 * (lam : ℝ) + (c₀ : ℝ) * (lam : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (le_trans hT (mul_le_mul_of_nonneg_left hG (by positivity))) (by positivity)
      _ = _ := ampS_pow4 _ _ _
  have hα0 : 0 ≤ phi (lam : ℝ) * c₀ * ((g : ℝ) ^ 4 / 4) :=
    mul_nonneg (mul_nonneg hφ0 hc0R) (by positivity)
  have hQ1 : (1 : ℝ) ≤ ((costS K e D (lamC (Wamp g lam DP) (Pamp g lam) g K ζ)
          (tC (Wamp g lam DP) (Pamp g lam) g K ζ (lineT g lam c₀)) : ℕ) : ℝ) + 1 := by
    have : (0 : ℝ) ≤ ((costS K e D (lamC (Wamp g lam DP) (Pamp g lam) g K ζ)
          (tC (Wamp g lam DP) (Pamp g lam) g K ζ (lineT g lam c₀)) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  refine le_trans (ampS_main_step _ _ _ _ hA hQ1 hQβ hα0) ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have f1 : 0 ≤ e * ζ * ((g : ℝ) ^ 4 * lam) := mul_nonneg (mul_nonneg he0 hζ0.le) hN0
  have f4 : 0 ≤ (c₀ : ℝ) * D * ((g : ℝ) ^ 4 * phi (lam : ℝ)) :=
    mul_nonneg (mul_nonneg hc0R hD) hX0
  have f5 : 0 ≤ (c₀ : ℝ) * ((g : ℝ) ^ 4 * phi (lam : ℝ)) := mul_nonneg hc0R hX0
  have f6 : 0 ≤ (9 + (DP : ℝ)) ^ 2 * D * ((g : ℝ) ^ 4 * phi (lam : ℝ)) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hD) hX0
  have hDP2 : (DP : ℝ) ≤ (9 + (DP : ℝ)) ^ 2 := by
    have h := sq_nonneg (DP : ℝ)
    have e9 : (9 + (DP : ℝ)) ^ 2 = 81 + 18 * DP + DP ^ 2 := by ring
    linarith
  have f7 : 0 ≤ ((9 + (DP : ℝ)) ^ 2 - DP) * ((g : ℝ) ^ 4 * phi (lam : ℝ)) :=
    mul_nonneg (by linarith) hX0
  have f8 : 0 ≤ (DP : ℝ) * ((g : ℝ) ^ 4 * phi (lam : ℝ)) := mul_nonneg hDP hX0
  have f9 : 0 ≤ D * ((g : ℝ) ^ 4 * phi (lam : ℝ)) := mul_nonneg hD hX0
  have f10 : 0 ≤ (g : ℝ) ^ 4 * lam / K := div_nonneg hN0 hKpos.le
  have hE : ((1 / Real.sqrt 2 + 8 * ζ) * e + 4 / (K : ℝ)) * (g : ℝ) ^ 4 * lam =
      (1 / Real.sqrt 2 + 8 * ζ) * e * ((g : ℝ) ^ 4 * lam) + 4 * ((g : ℝ) ^ 4 * lam / K) := by
    ring
  linarith [hZ, ha, hg3, hc0', f1, hg4X, hX1, f4, f5, f6, f7, f8, f9, f10, hE]

end RingCSP.Rcsp
