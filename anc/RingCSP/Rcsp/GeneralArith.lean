module

public import RingCSP.Rcsp.GenDefs
public import RingCSP.Rcsp.IterArith

@[expose] public section

namespace RingCSP.Rcsp

private lemma gaU33_ceil_le {x : ℝ} (hx : 1 ≤ x) : ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by
  have h := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ x)
  linarith

private lemma gaU33_one_le_two_rpow {B : ℝ} (hB : 1 ≤ B) : (1:ℝ) ≤ (2:ℝ) ^ B :=
  Real.one_le_rpow (by norm_num) (by linarith)

private lemma gaU33_t1 {B : ℝ} (hB : 1 ≤ B) : ((t1 B : ℕ) : ℝ) + 1 ≤ 6 * (2:ℝ) ^ B := by
  have h1 := gaU33_one_le_two_rpow hB
  have h2 := gaU33_ceil_le h1
  unfold t1
  push_cast
  linarith

private lemma gaU33_t2 {L B : ℝ} (g m : ℕ) (hL : 1 ≤ L) (hB : 1 ≤ B) (hm : (m:ℝ) ≤ L) :
    ((t2 L B g m : ℕ) : ℝ) + 1 ≤ 18 * L * (2:ℝ) ^ (tau L B g) * (2:ℝ) ^ B := by
  have h1 := gaU33_one_le_two_rpow hB
  have hτ0 : 0 ≤ tau L B g := by
    unfold tau
    have := div_nonneg (by linarith : (0:ℝ) ≤ L) (Nat.cast_nonneg g)
    linarith
  have hτ : (1:ℝ) ≤ (2:ℝ) ^ (tau L B g) := Real.one_le_rpow (by norm_num) hτ0
  have hc := gaU33_ceil_le hτ
  have hP := gaU33_t1 hB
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

private lemma gaU33_gT {lam g tM : ℕ} :
    ((gT lam g tM : ℕ) : ℝ) + 2
      ≤ 2 * (2:ℝ) ^ ((lam:ℝ) / 2) * ((g:ℝ) * ((tM:ℝ) + 1) + 2) + 3 := by
  have hl : (1:ℝ) ≤ (2:ℝ) ^ ((lam:ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hc := gaU33_ceil_le hl
  have hpos : (0:ℝ) ≤ (g:ℝ) * ((tM:ℝ) + 1) + 2 := by positivity
  have := mul_le_mul_of_nonneg_right hc hpos
  unfold gT
  push_cast
  linarith

private lemma gaU33_gLam {K g : ℕ} {W P : ℝ} (hW : 0 ≤ W) (hP : 0 ≤ P) :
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
private lemma gaU33_exp {K e L B l : ℝ} (hK : 256 ≤ K) (he0 : 0 < e) (he1 : e ≤ 1)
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
private lemma gaU33_main (K : ℕ) (e κ : ℝ) (hK : (256:ℝ) ≤ (K:ℝ)) (he0 : 0 < e) (he1 : e ≤ 1)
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
    have h := gaU33_gLam (K := K) (g := K ^ 6) (W := 2 * L) (P := 2 * tau L B (K ^ 6))
      (by linarith) (by linarith)
    rw [hsq] at h
    have heq : 2 * L / (K:ℝ) ^ 2 + 2 * (2 * tau L B (K ^ 6)) * (K:ℝ) ^ 3
        = 2 * (L / (K:ℝ) ^ 2) + 4 * (L / (K:ℝ) ^ 3) + 4 * (B * (K:ℝ) ^ 3) := by
      rw [htau]; field_simp; ring
    linarith [h, heq]
  generalize gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) = lam at hl ⊢
  have hl0 : (0:ℝ) ≤ (lam:ℝ) := Nat.cast_nonneg _
  have hsig := gaU33_exp hK he0 he1 hL hB hl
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
  have hT := gaU33_t2 (L := L) (B := B) (K ^ 6) m hL hB hm
  have hG := gaU33_gT (lam := lam) (g := K ^ 6) (tM := t2 L B (K ^ 6) m)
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

theorem general_arith (j : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L B : ℝ) (m : ℕ), 1 ≤ L → 1 ≤ B →
    (m : ℝ) ≤ L →
    (generalCost j L B m : ℝ) ≤
      C ^ B * (2 : ℝ) ^ ((3 * eseq j + 2 / ((Kseq j : ℕ) : ℝ) ^ 2) * L) * (L + 1) ^ 2 := by
  have hK : (256:ℝ) ≤ ((Kseq j : ℕ) : ℝ) := by
    have h1 : 256 ≤ Kseq j := le_trans (Nat.le_self_pow (Nat.succ_ne_zero j) 256) (Kseq_ge j)
    exact_mod_cast h1
  have he0 : 0 < eseq j := eseq_pos j
  have he1 : eseq j ≤ 1 := eseq_le_one j
  have hκ : 1 ≤ kseq j := one_le_kseq j
  have hK1 : (1:ℝ) ≤ ((Kseq j : ℕ) : ℝ) := by linarith
  have hK6 : (1:ℝ) ≤ ((Kseq j : ℕ) : ℝ) ^ 6 := one_le_pow₀ hK1
  have hD1 : (1:ℝ) ≤ 200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6 := by
    have := one_le_mul_of_one_le_of_one_le hκ hK6
    nlinarith
  have hc0 : (0:ℝ) ≤ 6 * ((Kseq j : ℕ) : ℝ) ^ 5 + 2 * ((Kseq j : ℕ) : ℝ) ^ 3 + 3 := by positivity
  refine ⟨200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6
      * (2:ℝ) ^ (6 * ((Kseq j : ℕ) : ℝ) ^ 5 + 2 * ((Kseq j : ℕ) : ℝ) ^ 3 + 3), ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le hD1 (Real.one_le_rpow (by norm_num) hc0)
  · intro L B m hL hB hm
    have key := gaU33_main (Kseq j) (eseq j) (kseq j) hK he0 he1 hκ L B m hL hB hm
    have hDnn : (0:ℝ) ≤ 200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6 := by linarith
    have hpowB : (200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6
        * (2:ℝ) ^ (6 * ((Kseq j : ℕ) : ℝ) ^ 5 + 2 * ((Kseq j : ℕ) : ℝ) ^ 3 + 3)) ^ B
        = (200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6) ^ B
          * (2:ℝ) ^ ((6 * ((Kseq j : ℕ) : ℝ) ^ 5 + 2 * ((Kseq j : ℕ) : ℝ) ^ 3 + 3) * B) := by
      rw [Real.mul_rpow hDnn (by positivity), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hDB : 200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6 ≤ (200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6) ^ B := by
      calc 200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6
          = (200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6) ^ (1:ℝ) := (Real.rpow_one _).symm
        _ ≤ (200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6) ^ B :=
          Real.rpow_le_rpow_of_exponent_le hD1 hB
    have hX : (200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6)
        * (2:ℝ) ^ ((6 * ((Kseq j : ℕ) : ℝ) ^ 5 + 2 * ((Kseq j : ℕ) : ℝ) ^ 3 + 3) * B)
        ≤ (200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6) ^ B
          * (2:ℝ) ^ ((6 * ((Kseq j : ℕ) : ℝ) ^ 5 + 2 * ((Kseq j : ℕ) : ℝ) ^ 3 + 3) * B) :=
      mul_le_mul_of_nonneg_right hDB (by positivity)
    have h2E : (0:ℝ) ≤ (2:ℝ) ^ ((3 * eseq j + 2 / ((Kseq j : ℕ) : ℝ) ^ 2) * L) := by positivity
    have hL2 : L ≤ (L + 1) ^ 2 := by nlinarith
    rw [hpowB]
    calc (generalCost j L B m : ℝ)
        ≤ 200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6 * L *
          ((2:ℝ) ^ ((3 * eseq j + 2 / ((Kseq j : ℕ) : ℝ) ^ 2) * L)
            * (2:ℝ) ^ ((6 * ((Kseq j : ℕ) : ℝ) ^ 5 + 2 * ((Kseq j : ℕ) : ℝ) ^ 3 + 3) * B)) := key
      _ = (200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6
          * (2:ℝ) ^ ((6 * ((Kseq j : ℕ) : ℝ) ^ 5 + 2 * ((Kseq j : ℕ) : ℝ) ^ 3 + 3) * B))
          * (2:ℝ) ^ ((3 * eseq j + 2 / ((Kseq j : ℕ) : ℝ) ^ 2) * L) * L := by ring
      _ ≤ ((200 * kseq j * ((Kseq j : ℕ) : ℝ) ^ 6) ^ B
          * (2:ℝ) ^ ((6 * ((Kseq j : ℕ) : ℝ) ^ 5 + 2 * ((Kseq j : ℕ) : ℝ) ^ 3 + 3) * B))
          * (2:ℝ) ^ ((3 * eseq j + 2 / ((Kseq j : ℕ) : ℝ) ^ 2) * L) * (L + 1) ^ 2 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hX h2E) hL2 (by linarith)
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hDnn _) (by positivity)) h2E

end RingCSP.Rcsp
