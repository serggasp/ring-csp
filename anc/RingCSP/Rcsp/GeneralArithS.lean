module

public import RingCSP.Rcsp.SqrtPhi
public import RingCSP.Rcsp.GeneralExplicit

@[expose] public section

namespace RingCSP.Rcsp

private lemma s18_ceil_le {x : ℝ} (hx : 1 ≤ x) : ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by
  have h := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ x)
  linarith

private lemma s18_one_le_two_rpow {B : ℝ} (hB : 1 ≤ B) : (1:ℝ) ≤ (2:ℝ) ^ B :=
  Real.one_le_rpow (by norm_num) (by linarith)

private lemma s18_t1 {B : ℝ} (hB : 1 ≤ B) : ((t1 B : ℕ) : ℝ) + 1 ≤ 6 * (2:ℝ) ^ B := by
  have h1 := s18_one_le_two_rpow hB
  have h2 := s18_ceil_le h1
  unfold t1
  push_cast
  linarith

private lemma s18_t2 {L B : ℝ} (g m : ℕ) (hL : 1 ≤ L) (hB : 1 ≤ B) (hm : (m:ℝ) ≤ L) :
    ((t2 L B g m : ℕ) : ℝ) + 1 ≤ 18 * L * (2:ℝ) ^ (tau L B g) * (2:ℝ) ^ B := by
  have h1 := s18_one_le_two_rpow hB
  have hτ0 : 0 ≤ tau L B g := by
    unfold tau
    have := div_nonneg (by linarith : (0:ℝ) ≤ L) (Nat.cast_nonneg g)
    linarith
  have hτ : (1:ℝ) ≤ (2:ℝ) ^ (tau L B g) := Real.one_le_rpow (by norm_num) hτ0
  have hc := s18_ceil_le hτ
  have hP := s18_t1 hB
  have hLB : 1 ≤ L * (2:ℝ) ^ B := one_le_mul_of_one_le_of_one_le hL h1
  have hLτB : 1 ≤ L * (2:ℝ) ^ (tau L B g) * (2:ℝ) ^ B :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL hτ) h1
  have hmP : (m:ℝ) * ((t1 B : ℝ) + 1) ≤ L * (6 * (2:ℝ) ^ B) :=
    mul_le_mul hm hP (by positivity) (by linarith)
  have hQ : (m:ℝ) * ((t1 B : ℝ) + 1) + 2 ≤ 8 * (L * (2:ℝ) ^ B) := by linarith
  have hprod : ((⌈(2:ℝ) ^ tau L B g⌉₊ : ℕ) : ℝ) * ((m:ℝ) * ((t1 B : ℝ) + 1) + 2)
      ≤ (2 * (2:ℝ) ^ tau L B g) * (8 * (L * (2:ℝ) ^ B)) :=
    mul_le_mul hc hQ (by positivity) (by positivity)
  unfold t2
  push_cast
  nlinarith [hprod, hLτB]

private lemma s18_gT {lam g tM : ℕ} :
    ((gT lam g tM : ℕ) : ℝ) + 2
      ≤ 2 * (2:ℝ) ^ ((lam:ℝ) / 2) * ((g:ℝ) * ((tM:ℝ) + 1) + 2) + 3 := by
  have hl : (1:ℝ) ≤ (2:ℝ) ^ ((lam:ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hc := s18_ceil_le hl
  have hpos : (0:ℝ) ≤ (g:ℝ) * ((tM:ℝ) + 1) + 2 := by positivity
  have := mul_le_mul_of_nonneg_right hc hpos
  unfold gT
  push_cast
  linarith

private lemma s18_gLam {K g : ℕ} {W P : ℝ} (hW : 0 ≤ W) (hP : 0 ≤ P) :
    (gLam K W P g : ℝ) ≤ W / (K:ℝ) ^ 2 + 2 * P * Real.sqrt (g:ℝ) + 2 := by
  have hy : 0 ≤ W / (K:ℝ) ^ 2 + 2 * P * Real.sqrt (g:ℝ) :=
    add_nonneg (div_nonneg hW (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) hP) (Real.sqrt_nonneg _))
  unfold gLam
  rw [Nat.cast_max, Nat.cast_one]
  apply max_le
  · linarith
  · have := Nat.ceil_lt_add_one hy
    linarith

/-- The exponent bound: `e K² λ + λ/2 + L/K⁶ + 2B ≤ (3e + 2/K²) L + c B`. -/
private lemma s18_exp {K e L B l : ℝ} (hK : 256 ≤ K) (he0 : 0 < e) (he1 : e ≤ 1)
    (hL : 1 ≤ L) (hB : 1 ≤ B)
    (hl : l ≤ 2 * (L / K ^ 2) + 4 * (L / K ^ 3) + 4 * (B * K ^ 3) + 2) :
    e * K ^ 2 * l + l / 2 + L / K ^ 6 + 2 * B
      ≤ (3 * e + 2 / K ^ 2) * L + (6 * K ^ 5 + 2 * K ^ 3 + 3) * B := by
  have hKpos : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hKne : K ≠ 0 := ne_of_gt hKpos
  have hL0 : 0 ≤ L := by linarith
  have hB0 : 0 ≤ B := by linarith
  have h1 : e * K ^ 2 * l ≤ e * K ^ 2 * (2 * (L / K ^ 2) + 4 * (L / K ^ 3) + 4 * (B * K ^ 3) + 2) :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  have h2 : e * K ^ 2 * (2 * (L / K ^ 2) + 4 * (L / K ^ 3) + 4 * (B * K ^ 3) + 2)
      = 2 * (e * L) + 4 * (e * (L / K)) + e * (4 * B * K ^ 5 + 2 * K ^ 2) := by
    field_simp
    ring
  have hLK : L / K ≤ L / 4 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]
    nlinarith
  have h3 : 4 * (e * (L / K)) ≤ e * L := by
    have := mul_le_mul_of_nonneg_left (show 4 * (L / K) ≤ L by linarith) he0.le
    linarith
  have h4 : e * (4 * B * K ^ 5 + 2 * K ^ 2) ≤ 6 * K ^ 5 * B := by
    have hX : 0 ≤ 4 * B * K ^ 5 + 2 * K ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB0) (pow_nonneg hKpos.le 5))
        (mul_nonneg (by norm_num) (sq_nonneg K))
    have hK2K5 : K ^ 2 ≤ K ^ 5 := pow_le_pow_right₀ hK1 (by norm_num)
    have hKB : K ^ 5 ≤ K ^ 5 * B := le_mul_of_one_le_right (pow_nonneg hKpos.le 5) hB
    have := mul_le_of_le_one_left hX he1
    linarith
  have h5 : l / 2 ≤ L / K ^ 2 + 2 * (L / K ^ 3) + 2 * (B * K ^ 3) + 1 := by linarith
  have hA : 2 * (L / K ^ 3) + L / K ^ 6 ≤ L / K ^ 2 := by
    have ht : 0 ≤ L / K ^ 2 := div_nonneg hL0 (sq_nonneg K)
    have e3 : L / K ^ 3 = (L / K ^ 2) * (1 / K) := by field_simp
    have e6 : L / K ^ 6 = (L / K ^ 2) * (1 / K) ^ 4 := by field_simp
    have hK256 : (256:ℝ) ≤ K := hK
    have hu : 1 / K ≤ 1 / 256 := one_div_le_one_div_of_le (by norm_num) hK256
    have hu0 : 0 ≤ 1 / K := div_nonneg zero_le_one hKpos.le
    have hu4 : (1 / K) ^ 4 ≤ 1 / 256 :=
      le_trans (pow_le_of_le_one hu0 (by linarith) (by norm_num)) hu
    rw [e3, e6]
    nlinarith [mul_le_mul_of_nonneg_left hu ht, mul_le_mul_of_nonneg_left hu4 ht]
  have e4 : (3 * e + 2 / K ^ 2) * L = 3 * (e * L) + 2 * (L / K ^ 2) := by ring
  rw [e4]
  linarith [h1, h2, h3, h4, h5, hA, hB]

/-- The bound for one fixed `K`, with the constants of the proof made explicit. -/
private lemma s18_main (K : ℕ) (e κ : ℝ) (hK : (256:ℝ) ≤ (K:ℝ)) (he0 : 0 < e) (he1 : e ≤ 1)
    (hκ : 1 ≤ κ) (L B : ℝ) (m : ℕ) (hL : 1 ≤ L) (hB : 1 ≤ B) (hm : (m:ℝ) ≤ L) :
    ((⌊κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ))⌋₊
      * (gT (gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6)) (K ^ 6) (t2 L B (K ^ 6) m) + 2) + 2 : ℕ) : ℝ)
    ≤ 200 * κ * (K:ℝ) ^ 6 * L *
      ((2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L) * (2:ℝ) ^ ((6 * (K:ℝ) ^ 5 + 2 * (K:ℝ) ^ 3 + 3) * B)) := by
  have hK1 : (1:ℝ) ≤ (K:ℝ) := by linarith
  have hKpos : (0:ℝ) < (K:ℝ) := by linarith
  have hL0 : (0:ℝ) ≤ L := by linarith
  have hB0 : (0:ℝ) ≤ B := by linarith
  have hgR : ((K ^ 6 : ℕ) : ℝ) = (K:ℝ) ^ 6 := by push_cast; ring
  have hsq : Real.sqrt ((K ^ 6 : ℕ) : ℝ) = (K:ℝ) ^ 3 := by
    rw [hgR, show (K:ℝ) ^ 6 = ((K:ℝ) ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have htau : tau L B (K ^ 6) = L / (K:ℝ) ^ 6 + B := by
    unfold tau; rw [hgR]
  have hτ0 : 0 ≤ tau L B (K ^ 6) := by
    rw [htau]
    have : 0 ≤ L / (K:ℝ) ^ 6 := div_nonneg hL0 (by positivity)
    linarith
  have hl : ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ)
      ≤ 2 * (L / (K:ℝ) ^ 2) + 4 * (L / (K:ℝ) ^ 3) + 4 * (B * (K:ℝ) ^ 3) + 2 := by
    have h := s18_gLam (K := K) (g := K ^ 6) (W := 2 * L) (P := 2 * tau L B (K ^ 6))
      (by linarith) (by linarith)
    rw [hsq] at h
    have heq : 2 * L / (K:ℝ) ^ 2 + 2 * (2 * tau L B (K ^ 6)) * (K:ℝ) ^ 3
        = 2 * (L / (K:ℝ) ^ 2) + 4 * (L / (K:ℝ) ^ 3) + 4 * (B * (K:ℝ) ^ 3) := by
      rw [htau]; field_simp; ring
    linarith [h, heq]
  generalize gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) = lam at hl ⊢
  have hl0 : (0:ℝ) ≤ (lam:ℝ) := Nat.cast_nonneg _
  have hsig := s18_exp hK he0 he1 hL hB hl
  have hpow : (2:ℝ) ^ (e * (K:ℝ) ^ 2 * (lam:ℝ)) * (2:ℝ) ^ ((lam:ℝ) / 2)
      * (2:ℝ) ^ (tau L B (K ^ 6)) * (2:ℝ) ^ B
      = (2:ℝ) ^ (e * (K:ℝ) ^ 2 * (lam:ℝ) + (lam:ℝ) / 2 + L / (K:ℝ) ^ 6 + 2 * B) := by
    rw [htau, ← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  have hpowle : (2:ℝ) ^ (e * (K:ℝ) ^ 2 * (lam:ℝ) + (lam:ℝ) / 2 + L / (K:ℝ) ^ 6 + 2 * B)
      ≤ (2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L) * (2:ℝ) ^ ((6 * (K:ℝ) ^ 5 + 2 * (K:ℝ) ^ 3 + 3) * B) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsig
  have hMle : (2:ℝ) ^ (e * (K:ℝ) ^ 2 * (lam:ℝ)) * (2:ℝ) ^ ((lam:ℝ) / 2)
      * (2:ℝ) ^ (tau L B (K ^ 6)) * (2:ℝ) ^ B
      ≤ (2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L) * (2:ℝ) ^ ((6 * (K:ℝ) ^ 5 + 2 * (K:ℝ) ^ 3 + 3) * B) := by
    rw [hpow]; exact hpowle
  have hPe : (1:ℝ) ≤ (2:ℝ) ^ (e * (K:ℝ) ^ 2 * (lam:ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (mul_nonneg he0.le (sq_nonneg _)) hl0)
  have hW : (1:ℝ) ≤ (2:ℝ) ^ ((lam:ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hτ1 : (1:ℝ) ≤ (2:ℝ) ^ (tau L B (K ^ 6)) := Real.one_le_rpow (by norm_num) hτ0
  have hB1 : (1:ℝ) ≤ (2:ℝ) ^ B := Real.one_le_rpow (by norm_num) hB0
  have hQ1 : (1:ℝ) ≤ 18 * L * (2:ℝ) ^ (tau L B (K ^ 6)) * (2:ℝ) ^ B := by
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL hτ1) hB1
    linarith
  have hK6 : (1:ℝ) ≤ (K:ℝ) ^ 6 := one_le_pow₀ hK1
  have hgQ : (1:ℝ) ≤ (K:ℝ) ^ 6 * (18 * L * (2:ℝ) ^ (tau L B (K ^ 6)) * (2:ℝ) ^ B) :=
    one_le_mul_of_one_le_of_one_le hK6 hQ1
  have hT := s18_t2 (L := L) (B := B) (K ^ 6) m hL hB hm
  have hG := s18_gT (lam := lam) (g := K ^ 6) (tM := t2 L B (K ^ 6) m)
  rw [hgR] at hG
  have hX : (K:ℝ) ^ 6 * (((t2 L B (K ^ 6) m : ℕ) : ℝ) + 1)
      ≤ (K:ℝ) ^ 6 * (18 * L * (2:ℝ) ^ (tau L B (K ^ 6)) * (2:ℝ) ^ B) :=
    mul_le_mul_of_nonneg_left hT (by positivity)
  have hS : (K:ℝ) ^ 6 * (((t2 L B (K ^ 6) m : ℕ) : ℝ) + 1) + 2
      ≤ 3 * ((K:ℝ) ^ 6 * (18 * L * (2:ℝ) ^ (tau L B (K ^ 6)) * (2:ℝ) ^ B)) := by
    linarith
  have hWS := mul_le_mul_of_nonneg_left hS
    (by positivity : (0:ℝ) ≤ 2 * (2:ℝ) ^ ((lam:ℝ) / 2))
  have hWP := one_le_mul_of_one_le_of_one_le hW hgQ
  have hF : ((gT lam (K ^ 6) (t2 L B (K ^ 6) m) : ℕ) : ℝ) + 2
      ≤ 9 * ((2:ℝ) ^ ((lam:ℝ) / 2) * ((K:ℝ) ^ 6 * (18 * L * (2:ℝ) ^ (tau L B (K ^ 6)) * (2:ℝ) ^ B))) := by
    linarith [hG, hWS, hWP]
  have hA0 : (0:ℝ) ≤ κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * (lam:ℝ)) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)
  have hA : ((⌊κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * (lam:ℝ))⌋₊ : ℕ) : ℝ)
      ≤ κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * (lam:ℝ)) := Nat.floor_le (by
        exact hA0)
  have hAF : ((⌊κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * (lam:ℝ))⌋₊ : ℕ) : ℝ)
      * (((gT lam (K ^ 6) (t2 L B (K ^ 6) m) : ℕ) : ℝ) + 2)
      ≤ (κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * (lam:ℝ)))
        * (9 * ((2:ℝ) ^ ((lam:ℝ) / 2) * ((K:ℝ) ^ 6 * (18 * L * (2:ℝ) ^ (tau L B (K ^ 6)) * (2:ℝ) ^ B)))) :=
    mul_le_mul hA hF (by positivity) hA0
  have hN : (1:ℝ) ≤ κ * (K:ℝ) ^ 6 * L :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ hK6) hL
  have hN0 : (0:ℝ) ≤ κ * (K:ℝ) ^ 6 * L := by linarith
  have hMone : (1:ℝ) ≤ (2:ℝ) ^ (e * (K:ℝ) ^ 2 * (lam:ℝ)) * (2:ℝ) ^ ((lam:ℝ) / 2)
      * (2:ℝ) ^ (tau L B (K ^ 6)) * (2:ℝ) ^ B :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hPe hW) hτ1) hB1
  have hNM1 : (1:ℝ) ≤ κ * (K:ℝ) ^ 6 * L * ((2:ℝ) ^ (e * (K:ℝ) ^ 2 * (lam:ℝ)) * (2:ℝ) ^ ((lam:ℝ) / 2)
      * (2:ℝ) ^ (tau L B (K ^ 6)) * (2:ℝ) ^ B) :=
    one_le_mul_of_one_le_of_one_le hN hMone
  have hNM := mul_le_mul_of_nonneg_left hMle hN0
  have hfin1 : κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * (lam:ℝ))
      * (9 * ((2:ℝ) ^ ((lam:ℝ) / 2) * ((K:ℝ) ^ 6 * (18 * L * (2:ℝ) ^ (tau L B (K ^ 6)) * (2:ℝ) ^ B))))
      = 162 * (κ * (K:ℝ) ^ 6 * L * ((2:ℝ) ^ (e * (K:ℝ) ^ 2 * (lam:ℝ)) * (2:ℝ) ^ ((lam:ℝ) / 2)
      * (2:ℝ) ^ (tau L B (K ^ 6)) * (2:ℝ) ^ B)) := by ring
  have hNX : 0 ≤ κ * (K:ℝ) ^ 6 * L * ((2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L)
      * (2:ℝ) ^ ((6 * (K:ℝ) ^ 5 + 2 * (K:ℝ) ^ 3 + 3) * B)) :=
    mul_nonneg hN0 (by positivity)
  push_cast
  nlinarith [hAF, hfin1, hNM, hNM1, hNX]

/-- The constant bound: `200 κ K⁶ ≤ 2^{2K⁵ - 2K³ - 3}` when `κ ≤ 2^{3K²}`, `K ≥ 256`. -/
private lemma s18_cbound (K : ℕ) (κ : ℝ) (hK : 256 ≤ K) (hκ0 : 0 ≤ κ)
    (hκle : κ ≤ (2:ℝ) ^ (3 * (K:ℝ) ^ 2)) :
    200 * κ * (K:ℝ) ^ 6 ≤ (2:ℝ) ^ (2 * (K:ℝ) ^ 5 - 2 * (K:ℝ) ^ 3 - 3) := by
  have hKR : (256:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have hK1 : (1:ℝ) ≤ (K:ℝ) := by linarith
  have hKle2 : (K:ℝ) ≤ (2:ℝ) ^ (K:ℝ) := by
    rw [Real.rpow_natCast]
    have h : K < 2 ^ K := Nat.lt_two_pow_self
    exact_mod_cast h.le
  have h6 : (K:ℝ) ^ 6 ≤ (2:ℝ) ^ ((K:ℝ) * 6) := by
    rw [show (2:ℝ) ^ ((K:ℝ) * 6) = ((2:ℝ) ^ (K:ℝ)) ^ 6 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num]
    exact pow_le_pow_left₀ (by positivity) hKle2 6
  have h200 : (200:ℝ) ≤ (2:ℝ) ^ (8:ℝ) := by
    rw [show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hκ' : 200 * κ ≤ (2:ℝ) ^ (8:ℝ) * (2:ℝ) ^ (3 * (K:ℝ) ^ 2) :=
    mul_le_mul h200 hκle hκ0 (by positivity)
  have hcomb : 200 * κ * (K:ℝ) ^ 6
      ≤ (2:ℝ) ^ (8:ℝ) * (2:ℝ) ^ (3 * (K:ℝ) ^ 2) * (2:ℝ) ^ ((K:ℝ) * 6) :=
    mul_le_mul hκ' h6 (by positivity) (by positivity)
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)] at hcomb
  refine hcomb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hK2 : (65536:ℝ) ≤ (K:ℝ) ^ 2 := by nlinarith
  have hK3 : (1:ℝ) ≤ (K:ℝ) ^ 3 := one_le_pow₀ hK1
  have hKK : (K:ℝ) ≤ (K:ℝ) ^ 2 := by nlinarith
  have e5 : (K:ℝ) ^ 5 = (K:ℝ) ^ 3 * (K:ℝ) ^ 2 := by ring
  have h5 : 5 * (K:ℝ) ^ 3 + 3 ≤ 2 * (K:ℝ) ^ 5 := by
    rw [e5]
    nlinarith [mul_le_mul_of_nonneg_left hK2 (by positivity : (0:ℝ) ≤ (K:ℝ) ^ 3)]
  have h3 : 3 * (K:ℝ) ^ 2 + (K:ℝ) * 6 + 8 ≤ 3 * (K:ℝ) ^ 3 := by
    have e3 : (K:ℝ) ^ 3 = (K:ℝ) * (K:ℝ) ^ 2 := by ring
    rw [e3]
    nlinarith
  linarith

/-- Combination: the explicit form of the bound. -/
private lemma s18_combine (K : ℕ) (e κ L B gen : ℝ) (hK : 256 ≤ K) (hκ0 : 0 ≤ κ)
    (hκle : κ ≤ (2:ℝ) ^ (3 * (K:ℝ) ^ 2)) (hL : 1 ≤ L) (hB : 1 ≤ B)
    (hgen : gen ≤ 200 * κ * (K:ℝ) ^ 6 * L *
      ((2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L) * (2:ℝ) ^ ((6 * (K:ℝ) ^ 5 + 2 * (K:ℝ) ^ 3 + 3) * B))) :
    gen ≤ (2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L + 8 * (K:ℝ) ^ 5 * B) * (L + 1) ^ 2 := by
  have hA := s18_cbound K κ hK hκ0 hκle
  have hKR : (256:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have hK1 : (1:ℝ) ≤ (K:ℝ) := by linarith
  have hK2 : (65536:ℝ) ≤ (K:ℝ) ^ 2 := by nlinarith
  have hc0 : 0 ≤ 2 * (K:ℝ) ^ 5 - 2 * (K:ℝ) ^ 3 - 3 := by
    have e5 : (K:ℝ) ^ 5 = (K:ℝ) ^ 3 * (K:ℝ) ^ 2 := by ring
    rw [e5]
    nlinarith [mul_le_mul_of_nonneg_left hK2 (by positivity : (0:ℝ) ≤ (K:ℝ) ^ 3)]
  have hL0 : (0:ℝ) ≤ L := by linarith
  have hcB : (2:ℝ) ^ (2 * (K:ℝ) ^ 5 - 2 * (K:ℝ) ^ 3 - 3)
      ≤ (2:ℝ) ^ ((2 * (K:ℝ) ^ 5 - 2 * (K:ℝ) ^ 3 - 3) * B) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [mul_nonneg hc0 (sub_nonneg.2 hB)])
  have hA2 := hA.trans hcB
  have hsplit : (2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L + 8 * (K:ℝ) ^ 5 * B)
      = (2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L) *
        ((2:ℝ) ^ ((2 * (K:ℝ) ^ 5 - 2 * (K:ℝ) ^ 3 - 3) * B) *
          (2:ℝ) ^ ((6 * (K:ℝ) ^ 5 + 2 * (K:ℝ) ^ 3 + 3) * B)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  rw [hsplit]
  have hX0 : (0:ℝ) ≤ (2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L) := by positivity
  have hY0 : (0:ℝ) ≤ (2:ℝ) ^ ((6 * (K:ℝ) ^ 5 + 2 * (K:ℝ) ^ 3 + 3) * B) := by positivity
  have hL2 : L ≤ (L + 1) ^ 2 := by nlinarith
  calc gen
      ≤ 200 * κ * (K:ℝ) ^ 6 * L *
        ((2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L) * (2:ℝ) ^ ((6 * (K:ℝ) ^ 5 + 2 * (K:ℝ) ^ 3 + 3) * B)) := hgen
    _ ≤ (2:ℝ) ^ ((2 * (K:ℝ) ^ 5 - 2 * (K:ℝ) ^ 3 - 3) * B) * L *
        ((2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L) * (2:ℝ) ^ ((6 * (K:ℝ) ^ 5 + 2 * (K:ℝ) ^ 3 + 3) * B)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA2 hL0) (mul_nonneg hX0 hY0)
    _ = (2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L) *
          ((2:ℝ) ^ ((2 * (K:ℝ) ^ 5 - 2 * (K:ℝ) ^ 3 - 3) * B) *
            (2:ℝ) ^ ((6 * (K:ℝ) ^ 5 + 2 * (K:ℝ) ^ 3 + 3) * B)) * L := by ring
    _ ≤ (2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L) *
          ((2:ℝ) ^ ((2 * (K:ℝ) ^ 5 - 2 * (K:ℝ) ^ 3 - 3) * B) *
            (2:ℝ) ^ ((6 * (K:ℝ) ^ 5 + 2 * (K:ℝ) ^ 3 + 3) * B)) * (L + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hL2 (by positivity)

/-- The `λ`-bound: `gLam ≤ L + 4BK³ + 2` for `K ≥ 256`, `L ≥ 1`, `B ≥ 1`. -/
private lemma s18_lam_le {K : ℕ} {L B : ℝ} (hK : (256:ℝ) ≤ (K:ℝ)) (hL : 1 ≤ L) (hB : 1 ≤ B) :
    ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ) ≤ L + 4 * B * (K:ℝ) ^ 3 + 2 := by
  have hK1 : (1:ℝ) ≤ (K:ℝ) := by linarith
  have hKpos : (0:ℝ) < (K:ℝ) := by linarith
  have hL0 : (0:ℝ) ≤ L := by linarith
  have hB0 : (0:ℝ) ≤ B := by linarith
  have hgR : ((K ^ 6 : ℕ) : ℝ) = (K:ℝ) ^ 6 := by push_cast; ring
  have hsq : Real.sqrt ((K ^ 6 : ℕ) : ℝ) = (K:ℝ) ^ 3 := by
    rw [hgR, show (K:ℝ) ^ 6 = ((K:ℝ) ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have htau : tau L B (K ^ 6) = L / (K:ℝ) ^ 6 + B := by
    unfold tau; rw [hgR]
  have hτ0 : 0 ≤ tau L B (K ^ 6) := by
    rw [htau]
    have : 0 ≤ L / (K:ℝ) ^ 6 := div_nonneg hL0 (by positivity)
    linarith
  have h := s18_gLam (K := K) (g := K ^ 6) (W := 2 * L) (P := 2 * tau L B (K ^ 6))
    (by linarith) (by linarith)
  rw [hsq] at h
  have heq : 2 * L / (K:ℝ) ^ 2 + 2 * (2 * tau L B (K ^ 6)) * (K:ℝ) ^ 3
      = 2 * (L / (K:ℝ) ^ 2) + 4 * (L / (K:ℝ) ^ 3) + 4 * (B * (K:ℝ) ^ 3) := by
    rw [htau]; field_simp; ring
  have hK2 : (4:ℝ) ≤ (K:ℝ) ^ 2 := by nlinarith
  have hK3 : (16:ℝ) ≤ (K:ℝ) ^ 3 := by nlinarith
  have h1 : L / (K:ℝ) ^ 2 ≤ L / 4 := by
    rw [div_le_div_iff₀ (pow_pos hKpos 2) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hK2 hL0]
  have h2 : L / (K:ℝ) ^ 3 ≤ L / 16 := by
    rw [div_le_div_iff₀ (pow_pos hKpos 3) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hK3 hL0]
  nlinarith [h, heq, h1, h2]

/-- The bound for `κ = 2` (used with the floor): `2^{eK²λ} (gT + 2) + 2 ≤ 2^{c} (L+1)²`. -/
private lemma s18_inner (K : ℕ) (e L B : ℝ) (m : ℕ) (hK : 256 ≤ K) (he0 : 0 < e) (he1 : e ≤ 1)
    (hL : 1 ≤ L) (hB : 1 ≤ B) (hm : (m:ℝ) ≤ L) :
    (2:ℝ) ^ (e * (K:ℝ) ^ 2 * ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ))
        * (((gT (gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6)) (K ^ 6) (t2 L B (K ^ 6) m) : ℕ) : ℝ) + 2)
      + 2
      ≤ (2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L + 8 * (K:ℝ) ^ 5 * B) * (L + 1) ^ 2 := by
  have hKR : (256:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have hKpos : (0:ℝ) < (K:ℝ) := by linarith
  have key := s18_main K e 2 hKR he0 he1 (by norm_num) L B m hL hB hm
  have hκle : (2:ℝ) ≤ (2:ℝ) ^ (3 * (K:ℝ) ^ 2) := by
    calc (2:ℝ) = (2:ℝ) ^ (1:ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2:ℝ) ^ (3 * (K:ℝ) ^ 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hexp0 : (0:ℝ) ≤ e * (K:ℝ) ^ 2 * ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg he0.le (sq_nonneg _)) (Nat.cast_nonneg _)
  have hpge : (1:ℝ) ≤ (2:ℝ) ^ (e * (K:ℝ) ^ 2 * ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ)) :=
    Real.one_le_rpow (by norm_num) hexp0
  have hfl : (2:ℝ) ^ (e * (K:ℝ) ^ 2 * ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ))
      ≤ ((⌊(2:ℝ) * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ))⌋₊ : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((2:ℝ) * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ)))
    linarith
  have hY0 : (0:ℝ) ≤ ((gT (gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6)) (K ^ 6) (t2 L B (K ^ 6) m) : ℕ) : ℝ) + 2 := by
    positivity
  have hgen : (2:ℝ) ^ (e * (K:ℝ) ^ 2 * ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ))
        * (((gT (gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6)) (K ^ 6) (t2 L B (K ^ 6) m) : ℕ) : ℝ) + 2)
        + 2
      ≤ 200 * 2 * (K:ℝ) ^ 6 * L *
        ((2:ℝ) ^ ((3 * e + 2 / (K:ℝ) ^ 2) * L) * (2:ℝ) ^ ((6 * (K:ℝ) ^ 5 + 2 * (K:ℝ) ^ 3 + 3) * B)) := by
    have hmul := mul_le_mul_of_nonneg_right hfl hY0
    push_cast at key
    linarith [key]
  exact s18_combine K e 2 L B _ hK (by norm_num) hκle hL hB hgen

/-- The floor step: `⌊2^{a+b}⌋ Y + 2 ≤ 2^b (2^a Y + 2)` for `a, b, Y ≥ 0`. -/
private lemma s18_floor_step (a b Y : ℝ) (_ha : 0 ≤ a) (hb : 0 ≤ b) (hY : 0 ≤ Y) :
    ((⌊(2:ℝ) ^ (a + b)⌋₊ : ℕ) : ℝ) * Y + 2 ≤ (2:ℝ) ^ b * ((2:ℝ) ^ a * Y + 2) := by
  have h1 : ((⌊(2:ℝ) ^ (a + b)⌋₊ : ℕ) : ℝ) ≤ (2:ℝ) ^ (a + b) :=
    Nat.floor_le (by positivity)
  have h2 : (2:ℝ) ^ (a + b) = (2:ℝ) ^ a * (2:ℝ) ^ b := Real.rpow_add (by norm_num) _ _
  have h3 : ((⌊(2:ℝ) ^ (a + b)⌋₊ : ℕ) : ℝ) * Y ≤ (2:ℝ) ^ a * (2:ℝ) ^ b * Y := by
    rw [← h2]
    exact mul_le_mul_of_nonneg_right h1 hY
  have hq : (1:ℝ) ≤ (2:ℝ) ^ b := Real.one_le_rpow (by norm_num) hb
  have hp : (0:ℝ) ≤ (2:ℝ) ^ a := by positivity
  nlinarith [h3, mul_nonneg hp hY, hq]

theorem general_arith_S (K : ℕ) (hK : 256 ≤ K) (e D : ℝ) (he0 : 0 < e) (he1 : e ≤ 1)
    (hD : 0 ≤ D) (L B : ℝ) (m : ℕ) (hL : 1 ≤ L) (hB : 1 ≤ B) (hm : (m : ℝ) ≤ L) :
    (generalCostG K e D L B m : ℝ) ≤
      (2 : ℝ) ^ ((3 * e + 2 / (K : ℝ) ^ 2) * L + 8 * (K : ℝ) ^ 5 * B +
        D * phi (L + 4 * B * (K : ℝ) ^ 3 + 2)) * (L + 1) ^ 2 := by
  have hKR : (256:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have hL0 : (0:ℝ) ≤ L := by linarith
  have hΛ1 : (1:ℝ) ≤ ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ) := by
    have : 1 ≤ gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) := le_max_left _ _
    exact_mod_cast this
  have hΛM := s18_lam_le (K := K) (L := L) (B := B) hKR hL hB
  have hphi : phi ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ)
      ≤ phi (L + 4 * B * (K : ℝ) ^ 3 + 2) := phi_mono hΛ1 hΛM
  have hbD : D * phi ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ)
      ≤ D * phi (L + 4 * B * (K : ℝ) ^ 3 + 2) := mul_le_mul_of_nonneg_left hphi hD
  have hb0 : 0 ≤ D * phi ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ) :=
    mul_nonneg hD (phi_nonneg (by linarith))
  -- the floor step: `⌊2^{a+b}⌋ Y + 2 ≤ 2^b (2^a Y + 2)`
  have hcost : (generalCostG K e D L B m : ℝ) ≤
      (2:ℝ) ^ (D * phi ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ)) *
        ((2:ℝ) ^ (e * (K:ℝ) ^ 2 * ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ))
          * (((gT (gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6)) (K ^ 6) (t2 L B (K ^ 6) m) : ℕ) : ℝ) + 2)
          + 2) := by
    unfold generalCostG
    push_cast
    have ha : 0 ≤ e * (K:ℝ) ^ 2 * ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ) :=
      mul_nonneg (mul_nonneg he0.le (sq_nonneg _)) (Nat.cast_nonneg _)
    have hY : (0:ℝ) ≤ ((gT (gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6)) (K ^ 6) (t2 L B (K ^ 6) m) : ℕ) : ℝ) + 2 := by
      positivity
    exact s18_floor_step _ _ _ ha hb0 hY
  -- combine
  have hinner := s18_inner K e L B m hK he0 he1 hL hB hm
  have hpow1 : (2:ℝ) ^ (D * phi ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ))
      ≤ (2:ℝ) ^ (D * phi (L + 4 * B * (K : ℝ) ^ 3 + 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hbD
  have hX0 : (0:ℝ) ≤ (2:ℝ) ^ (e * (K:ℝ) ^ 2 * ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ))
      * (((gT (gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6)) (K ^ 6) (t2 L B (K ^ 6) m) : ℕ) : ℝ) + 2)
      + 2 := by positivity
  calc (generalCostG K e D L B m : ℝ)
      ≤ (2:ℝ) ^ (D * phi ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ)) *
        ((2:ℝ) ^ (e * (K:ℝ) ^ 2 * ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ))
          * (((gT (gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6)) (K ^ 6) (t2 L B (K ^ 6) m) : ℕ) : ℝ) + 2)
          + 2) := hcost
    _ ≤ (2:ℝ) ^ (D * phi (L + 4 * B * (K : ℝ) ^ 3 + 2)) *
        ((2:ℝ) ^ ((3 * e + 2 / (K : ℝ) ^ 2) * L + 8 * (K : ℝ) ^ 5 * B) * (L + 1) ^ 2) :=
      mul_le_mul hpow1 hinner hX0 (by positivity)
    _ = (2 : ℝ) ^ ((3 * e + 2 / (K : ℝ) ^ 2) * L + 8 * (K : ℝ) ^ 5 * B +
        D * phi (L + 4 * B * (K : ℝ) ^ 3 + 2)) * (L + 1) ^ 2 := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)
        ((3 * e + 2 / (K : ℝ) ^ 2) * L + 8 * (K : ℝ) ^ 5 * B) (D * phi (L + 4 * B * (K : ℝ) ^ 3 + 2))]
      ring

end RingCSP.Rcsp
