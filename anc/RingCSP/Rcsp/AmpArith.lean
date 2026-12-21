module

public import RingCSP.Rcsp.AmpDefs

@[expose] public section

namespace RingCSP.Rcsp

private lemma rho_bounds : 0 ≤ rho ∧ rho ≤ 1 := by
  have h0 : 0 ≤ Real.logb 2 12 := Real.logb_nonneg (by norm_num) (by norm_num)
  have h4 : Real.logb 2 12 ≤ 4 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num),
      show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  unfold rho
  constructor <;> linarith

private lemma le_two_rpow_nat (n : ℕ) : (n:ℝ) ≤ (2:ℝ) ^ (n:ℝ) := by
  rw [Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

private lemma exp_ineq (k e lam L N r : ℝ) (hk : 2 ≤ k) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hlam : 1 ≤ lam) (hL : L ≤ (r * k ^ 22 + k ^ 16 + 2 * k ^ 21 + 2) * lam) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hN : N ≤ k ^ 24) (hL0 : 0 ≤ L) :
    11 + N + e * k ^ 2 * L + L / 2 + k ^ 18 * lam + lam + k ^ 24 ≤
      2 * k ^ 24 + ((r + 3 / k) * e + 1 / k) * k ^ 24 * lam := by
  have hk0 : k ≠ 0 := by intro h; rw [h] at hk; norm_num at hk
  have hc : ((r + 3 / k) * e + 1 / k) * k ^ 24 = r * e * k ^ 24 + 3 * e * k ^ 23 + k ^ 23 := by
    field_simp
  rw [hc]
  have hE : e * k ^ 2 * L ≤ e * k ^ 2 * ((r * k ^ 22 + k ^ 16 + 2 * k ^ 21 + 2) * lam) :=
    mul_le_mul_of_nonneg_left hL (mul_nonneg he0 (by positivity))
  have hk1 : (1:ℝ) ≤ k := by linarith
  have h5 : (32:ℝ) ≤ k ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hk 5
    norm_num at this; linarith
  have hk2 : k ^ 2 ≤ k ^ 18 := pow_le_pow_right₀ hk1 (by norm_num)
  have hk4 : (16:ℝ) ≤ k ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hk 4
    norm_num at this; linarith
  have hk2' : (4:ℝ) ≤ k ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hk 2
    norm_num at this; linarith
  have h16 : (1:ℝ) ≤ k ^ 16 := one_le_pow₀ hk1
  have f1 : 2 * k ^ 22 ≤ k ^ 22 * k := by
    have := mul_le_mul_of_nonneg_left hk (by positivity : (0:ℝ) ≤ k ^ 22)
    linarith
  have f2 : 2 * k ^ 21 ≤ k ^ 22 := by
    have := mul_le_mul_of_nonneg_left hk (by positivity : (0:ℝ) ≤ k ^ 21)
    linarith
  have g1 : 16 * k ^ 18 ≤ k ^ 22 := by
    have := mul_le_mul_of_nonneg_left hk4 (by positivity : (0:ℝ) ≤ k ^ 18)
    linarith
  have g2 : 4 * k ^ 16 ≤ k ^ 18 := by
    have := mul_le_mul_of_nonneg_left hk2' (by positivity : (0:ℝ) ≤ k ^ 16)
    linarith
  have hr : r * k ^ 22 ≤ k ^ 22 := by
    have := mul_le_mul_of_nonneg_right hr1 (by positivity : (0:ℝ) ≤ k ^ 22)
    linarith
  have hD : 11 ≤ k ^ 23 - r * k ^ 22 / 2 - k ^ 21 - k ^ 18 - k ^ 16 / 2 - 2 := by
    linarith
  have hpos : 0 ≤ k ^ 23 - k ^ 18 - 2 * k ^ 2 := by
    have : (0:ℝ) ≤ k ^ 2 := by positivity
    linarith
  have hpos' : 0 ≤ e * (k ^ 23 - k ^ 18 - 2 * k ^ 2) := mul_nonneg he0 hpos
  have hDlam : (k ^ 23 - r * k ^ 22 / 2 - k ^ 21 - k ^ 18 - k ^ 16 / 2 - 2) ≤
      (k ^ 23 - r * k ^ 22 / 2 - k ^ 21 - k ^ 18 - k ^ 16 / 2 - 2) * lam :=
    le_mul_of_one_le_right (by linarith) hlam
  have hpl : 0 ≤ e * (k ^ 23 - k ^ 18 - 2 * k ^ 2) * lam :=
    mul_nonneg hpos' (by linarith)
  nlinarith [hE, hN, hL, hL0, hpl, hDlam, hD]

private lemma lam'_le (K g : ℕ) (hg : (g:ℝ) = (K:ℝ) ^ 6) (hK : 2 ≤ K) (lam : ℕ) (hlam : 1 ≤ lam) :
    ((gLam K ((rho * (g:ℝ) ^ 4 + (g:ℝ) ^ 3) * lam) ((g:ℝ) ^ 3 * lam) g : ℕ) : ℝ) ≤
      (rho * (K:ℝ) ^ 22 + (K:ℝ) ^ 16 + 2 * (K:ℝ) ^ 21 + 2) * lam := by
  have hK' : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hlam' : (1:ℝ) ≤ lam := by exact_mod_cast hlam
  have hr := rho_bounds
  have hsq : Real.sqrt (g:ℝ) = (K:ℝ) ^ 3 := by
    rw [hg, show ((K:ℝ) ^ 6) = ((K:ℝ) ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hx : ((rho * (g:ℝ) ^ 4 + (g:ℝ) ^ 3) * lam) / (K:ℝ) ^ 2 + 2 * ((g:ℝ) ^ 3 * lam) * Real.sqrt (g:ℝ)
      = (rho * (K:ℝ) ^ 22 + (K:ℝ) ^ 16 + 2 * (K:ℝ) ^ 21) * lam := by
    rw [hsq, hg]
    field_simp
  have hC0 : 0 ≤ rho * (K:ℝ) ^ 22 + (K:ℝ) ^ 16 + 2 * (K:ℝ) ^ 21 := by
    have h1 := mul_nonneg hr.1 (by positivity : (0:ℝ) ≤ (K:ℝ) ^ 22)
    have h2 : (0:ℝ) ≤ (K:ℝ) ^ 16 := by positivity
    have h3 : (0:ℝ) ≤ (K:ℝ) ^ 21 := by positivity
    linarith
  have hx0 : 0 ≤ ((rho * (g:ℝ) ^ 4 + (g:ℝ) ^ 3) * lam) / (K:ℝ) ^ 2 + 2 * ((g:ℝ) ^ 3 * lam) * Real.sqrt (g:ℝ) := by
    rw [hx]; exact mul_nonneg hC0 (by linarith)
  have hc := (Nat.ceil_lt_add_one hx0).le
  unfold gLam
  rw [Nat.cast_max, Nat.cast_one]
  apply max_le
  · nlinarith [mul_nonneg hC0 (by linarith : (0:ℝ) ≤ lam)]
  · nlinarith [hc, hx, hlam']

private lemma amp_main (K g : ℕ) (hK : 2 ≤ K) (lam : ℕ) (hlam : 1 ≤ lam) (e κ : ℝ) (he : 0 < e)
    (he1 : e ≤ 1) (hκ : 1 ≤ κ) (N : ℕ) (hg : (g:ℝ) = (K:ℝ) ^ 6) (hN : (N:ℝ) ≤ (K:ℝ) ^ 24) :
    3 * (2 ^ N * (Grid.ampTerm K g lam e κ + 1) + 1) + 2 ≤
      ⌊κ * (2:ℝ) ^ (2 * (K:ℝ) ^ 24) * (2:ℝ) ^ (((rho + 3 / K) * e + 1 / K) * (K:ℝ) ^ 24 * lam)⌋₊ := by
  have hK' : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hlam' : (1:ℝ) ≤ lam := by exact_mod_cast hlam
  have hr := rho_bounds
  have hg1 : (1:ℝ) ≤ g := by rw [hg]; exact one_le_pow₀ (by linarith)
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = gLam K ((rho * (g:ℝ) ^ 4 + (g:ℝ) ^ 3) * lam) ((g:ℝ) ^ 3 * lam) g :=
    ⟨_, rfl⟩
  have hLb : (L:ℝ) ≤ (rho * (K:ℝ) ^ 22 + (K:ℝ) ^ 16 + 2 * (K:ℝ) ^ 21 + 2) * lam := by
    rw [hLdef]; exact lam'_le K g hg hK lam hlam
  have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have hAmp : Grid.ampTerm K g lam e κ =
      ⌊κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * L)⌋₊ * (gT L g (Grid.tRow g lam) + 2) + 2 := by
    unfold Grid.ampTerm; rw [← hLdef]
  rw [hAmp]
  obtain ⟨a, ha_def⟩ : ∃ a : ℕ, a = ⌊κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * L)⌋₊ := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : ℕ, c = ⌈(2:ℝ) ^ ((L:ℝ) / 2)⌉₊ := ⟨_, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ T : ℕ, T = Grid.tRow g lam := ⟨_, rfl⟩
  rw [← ha_def, ← hT_def]
  have hgT : gT L g T = c * (g * (T + 1) + 2) + 1 := by
    rw [hc_def, hT_def]; rfl
  rw [hgT]
  have hP1 : (1:ℝ) ≤ (2:ℝ) ^ ((L:ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hX1ge : 1 ≤ κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * L) := by
    apply one_le_mul_of_one_le_of_one_le hκ
    exact Real.one_le_rpow (by norm_num) (mul_nonneg (mul_nonneg he.le (by positivity)) hL0)
  have ha : (a:ℝ) ≤ κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * L) := by
    rw [ha_def]
    exact Nat.floor_le (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _))
  have hc : (c:ℝ) ≤ 2 * (2:ℝ) ^ ((L:ℝ) / 2) := by
    rw [hc_def]
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) ((L:ℝ) / 2))
    linarith
  obtain ⟨Zr, hZr⟩ : ∃ z : ℝ, z = (2:ℝ) ^ (g ^ 3 * lam) := ⟨_, rfl⟩
  obtain ⟨Qr, hQr⟩ : ∃ q : ℝ, q = ((g:ℝ) + (g:ℝ) ^ 3) * (3 * lam + 8) + 2 := ⟨_, rfl⟩
  have hT : (T:ℝ) = Zr * Qr + 1 := by
    rw [hT_def, Grid.tRow, hZr, hQr]; push_cast; ring
  have hZ1 : 1 ≤ Zr := by rw [hZr]; exact one_le_pow₀ (by norm_num)
  have hS : (1:ℝ) ≤ (g:ℝ) + (g:ℝ) ^ 3 := by
    have := one_le_pow₀ (n := 3) hg1; linarith
  have h2l : (1:ℝ) ≤ (2:ℝ) ^ lam := one_le_pow₀ (by norm_num)
  have hlt : (lam:ℝ) + 1 ≤ (2:ℝ) ^ lam := by
    have h := (Nat.lt_two_pow_self (n := lam))
    have h' : lam + 1 ≤ 2 ^ lam := h
    exact_mod_cast h'
  have hQ : Qr ≤ 13 * (((g:ℝ) + (g:ℝ) ^ 3) * (2:ℝ) ^ lam) := by
    rw [hQr]
    have hSl : 1 ≤ ((g:ℝ) + (g:ℝ) ^ 3) * (2:ℝ) ^ lam := one_le_mul_of_one_le_of_one_le hS h2l
    have h11 : 3 * (lam:ℝ) + 8 ≤ 11 * (2:ℝ) ^ lam := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h11 (by linarith : (0:ℝ) ≤ (g:ℝ) + (g:ℝ) ^ 3)]
  have hQ1 : 1 ≤ Qr := by
    rw [hQr]
    have : 0 ≤ ((g:ℝ) + (g:ℝ) ^ 3) * (3 * lam + 8) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hZQ : 1 ≤ Zr * Qr := one_le_mul_of_one_le_of_one_le hZ1 hQ1
  have hgZ : 1 ≤ (g:ℝ) * (Zr * Qr) := one_le_mul_of_one_le_of_one_le hg1 hZQ
  have hT1 : (T:ℝ) + 1 ≤ 3 * (Zr * Qr) := by rw [hT]; linarith
  have hgT1 : (g:ℝ) * ((T:ℝ) + 1) + 2 ≤ 5 * ((g:ℝ) * (Zr * Qr)) := by
    linarith [mul_le_mul_of_nonneg_left hT1 (by linarith : (0:ℝ) ≤ g)]
  have hPZ : 1 ≤ (2:ℝ) ^ ((L:ℝ) / 2) * ((g:ℝ) * (Zr * Qr)) := one_le_mul_of_one_le_of_one_le hP1 hgZ
  have hcg : (c:ℝ) * ((g:ℝ) * ((T:ℝ) + 1) + 2) ≤
      (2 * (2:ℝ) ^ ((L:ℝ) / 2)) * (5 * ((g:ℝ) * (Zr * Qr))) :=
    mul_le_mul hc hgT1 (by positivity) (by positivity)
  have hW : 0 ≤ (2:ℝ) ^ ((L:ℝ) / 2) * Zr * (2:ℝ) ^ lam :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  have hgS : (g:ℝ) * ((g:ℝ) + (g:ℝ) ^ 3) ≤ 2 * (g:ℝ) ^ 4 := by
    have : (g:ℝ) ^ 2 ≤ (g:ℝ) ^ 4 := pow_le_pow_right₀ hg1 (by norm_num)
    nlinarith
  have hGT : (c:ℝ) * ((g:ℝ) * ((T:ℝ) + 1) + 2) + 1 + 2 ≤
      338 * ((2:ℝ) ^ ((L:ℝ) / 2) * Zr * (2:ℝ) ^ lam * (g:ℝ) ^ 4) := by
    have h13 : 0 ≤ 13 * ((2:ℝ) ^ ((L:ℝ) / 2) * (g:ℝ) * Zr) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
    have hq := mul_le_mul_of_nonneg_left hQ h13
    have hws := mul_le_mul_of_nonneg_left hgS hW
    linarith [hcg, hPZ, hq, hws]
  have hGa0 : 0 ≤ (c:ℝ) * ((g:ℝ) * ((T:ℝ) + 1) + 2) + 1 + 2 := by positivity
  have hY0 : 1 ≤ κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * L) *
      ((2:ℝ) ^ ((L:ℝ) / 2) * Zr * (2:ℝ) ^ lam * (g:ℝ) ^ 4) := by
    apply one_le_mul_of_one_le_of_one_le hX1ge
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hP1 hZ1) h2l) (one_le_pow₀ hg1)
  have hA : (a:ℝ) * ((c:ℝ) * ((g:ℝ) * ((T:ℝ) + 1) + 2) + 1 + 2) ≤
      338 * (κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * L) *
        ((2:ℝ) ^ ((L:ℝ) / 2) * Zr * (2:ℝ) ^ lam * (g:ℝ) ^ 4)) := by
    have h1 := mul_le_mul_of_nonneg_right ha hGa0
    have h2 := mul_le_mul_of_nonneg_left hGT (by linarith : (0:ℝ) ≤ κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * L))
    linarith [h1, h2]
  have h2N : (1:ℝ) ≤ (2:ℝ) ^ N := one_le_pow₀ (by norm_num)
  have hfinLHS : 3 * ((2:ℝ) ^ N * ((a:ℝ) * ((c:ℝ) * ((g:ℝ) * ((T:ℝ) + 1) + 2) + 1 + 2) + 2 + 1) + 1) + 2 ≤
      2048 * (2:ℝ) ^ N * (κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * L) *
        ((2:ℝ) ^ ((L:ℝ) / 2) * Zr * (2:ℝ) ^ lam * (g:ℝ) ^ 4)) := by
    have h3 := mul_le_mul_of_nonneg_left hA (by positivity : (0:ℝ) ≤ (2:ℝ) ^ N)
    have h4 : (1:ℝ) ≤ (2:ℝ) ^ N * (κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * L) *
        ((2:ℝ) ^ ((L:ℝ) / 2) * Zr * (2:ℝ) ^ lam * (g:ℝ) ^ 4)) :=
      one_le_mul_of_one_le_of_one_le h2N hY0
    have h5 := mul_le_mul_of_nonneg_left hY0 (by positivity : (0:ℝ) ≤ (2:ℝ) ^ N)
    linarith [h3, h4, h5]
  -- convert to a single power of two
  have hZr' : Zr = (2:ℝ) ^ (((K:ℝ) ^ 18) * lam) := by
    rw [hZr, ← Real.rpow_natCast]
    congr 1
    push_cast
    rw [hg]; ring
  have hM' : (K:ℝ) ^ 24 ≤ (2:ℝ) ^ ((K:ℝ) ^ 24) := by
    have := le_two_rpow_nat (K ^ 24)
    push_cast at this
    exact this
  have hg4 : (g:ℝ) ^ 4 ≤ (2:ℝ) ^ ((K:ℝ) ^ 24) := by
    rw [show (g:ℝ) ^ 4 = (K:ℝ) ^ 24 by rw [hg]; ring]; exact hM'
  have hYle := exp_ineq K e lam L N rho hK' he.le he1 hlam' hLb hr.1 hr.2 hN hL0
  have hYmono : κ * (2:ℝ) ^ ((11:ℝ) + (N:ℝ) + e * (K:ℝ) ^ 2 * L + L / 2 + (K:ℝ) ^ 18 * lam + lam + (K:ℝ) ^ 24)
      ≤ κ * (2:ℝ) ^ (2 * (K:ℝ) ^ 24 + ((rho + 3 / K) * e + 1 / K) * (K:ℝ) ^ 24 * lam) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hYle) (by linarith)
  have e2048 : (2048:ℝ) = (2:ℝ) ^ ((11:ℕ):ℝ) := by
    rw [Real.rpow_natCast]; norm_num
  have hEq : κ * (2:ℝ) ^ ((11:ℝ) + (N:ℝ) + e * (K:ℝ) ^ 2 * L + L / 2 + (K:ℝ) ^ 18 * lam + lam + (K:ℝ) ^ 24)
      = 2048 * (2:ℝ) ^ (N:ℝ) * (κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * L) *
        ((2:ℝ) ^ ((L:ℝ) / 2) * (2:ℝ) ^ ((K:ℝ) ^ 18 * lam) * (2:ℝ) ^ (lam:ℝ) * (2:ℝ) ^ ((K:ℝ) ^ 24))) := by
    rw [e2048]
    simp only [Real.rpow_add two_pos]
    push_cast
    ring
  have hsplit : κ * (2:ℝ) ^ (2 * (K:ℝ) ^ 24) * (2:ℝ) ^ (((rho + 3 / K) * e + 1 / K) * (K:ℝ) ^ 24 * lam)
      = κ * (2:ℝ) ^ (2 * (K:ℝ) ^ 24 + ((rho + 3 / K) * e + 1 / K) * (K:ℝ) ^ 24 * lam) := by
    rw [Real.rpow_add two_pos]; ring
  have hpow : (2:ℝ) ^ N = (2:ℝ) ^ (N:ℝ) := (Real.rpow_natCast 2 N).symm
  have hYfin : κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * L) *
      ((2:ℝ) ^ ((L:ℝ) / 2) * Zr * (2:ℝ) ^ lam * (g:ℝ) ^ 4) ≤
      κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * L) *
        ((2:ℝ) ^ ((L:ℝ) / 2) * Zr * (2:ℝ) ^ lam * (2:ℝ) ^ ((K:ℝ) ^ 24)) := by
    have hpos : 0 ≤ κ * (2:ℝ) ^ (e * (K:ℝ) ^ 2 * L) * ((2:ℝ) ^ ((L:ℝ) / 2) * Zr * (2:ℝ) ^ lam) :=
      mul_nonneg (by linarith) hW
    linarith [mul_le_mul_of_nonneg_left hg4 hpos]
  have hmul := mul_le_mul_of_nonneg_left hYfin (by positivity : (0:ℝ) ≤ 2048 * (2:ℝ) ^ (N:ℝ))
  have hpowlam : (2:ℝ) ^ lam = (2:ℝ) ^ (lam:ℝ) := (Real.rpow_natCast 2 lam).symm
  rw [hZr', hpowlam] at hmul hfinLHS
  apply Nat.le_floor
  push_cast
  rw [hpow] at hfinLHS ⊢
  rw [hsplit]
  linarith [hfinLHS, hmul, hEq, hYmono]

theorem amp_arith (K : ℕ) (hK : 2 ≤ K) (lam : ℕ) (hlam : 1 ≤ lam) (e κ : ℝ) (he : 0 < e)
    (he1 : e ≤ 1) (hκ : 1 ≤ κ) (N : ℕ) (hN : N ≤ (K ^ 6) ^ 4) :
    3 * (2 ^ N * (Grid.ampTerm K (K ^ 6) lam e κ + 1) + 1) + 2 ≤
      ⌊κ * (2 : ℝ) ^ (2 * ((K ^ 12 : ℕ) : ℝ) ^ 2) *
        (2 : ℝ) ^ (((rho + 3 / K) * e + 1 / K) * ((K ^ 12 : ℕ) : ℝ) ^ 2 * lam)⌋₊ := by
  have h24 : ((K ^ 12 : ℕ) : ℝ) ^ 2 = (K:ℝ) ^ 24 := by push_cast; ring
  have hN' : (N:ℝ) ≤ (K:ℝ) ^ 24 := by
    calc (N:ℝ) ≤ (((K ^ 6) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hN
      _ = (K:ℝ) ^ 24 := by push_cast; ring
  rw [h24]
  exact amp_main K (K ^ 6) hK lam hlam e κ he he1 hκ N (by rw [Nat.cast_pow]) hN'

end RingCSP.Rcsp
