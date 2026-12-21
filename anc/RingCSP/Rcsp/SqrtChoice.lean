module

public import RingCSP.Rcsp.SqrtParams2
public import RingCSP.Rcsp.SqrtPhi

@[expose] public section

namespace RingCSP.Rcsp

/-- `log₂ y ≤ 6 w` when `0 < y ≤ w⁴` and `w > 0`. -/
private lemma sqrtChoice_logb_le {y w : ℝ} (hy : 0 < y) (hw : 0 < w) (h : y ≤ w ^ 4) :
    Real.logb 2 y ≤ 6 * w := by
  have h1 : Real.log y ≤ Real.log (w ^ 4) := Real.log_le_log hy h
  have h2 : Real.log (w ^ 4) = 4 * Real.log w := by
    rw [Real.log_pow]; norm_num
  have h3 : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw
  have h4 : Real.log y ≤ 4 * w := by linarith
  have h5 := Real.log_two_gt_d9
  have hl2 : 0 < Real.log 2 := by norm_num at h5 ⊢; linarith
  have hl2' : (0:ℝ) ≤ Real.log 2 - 2 / 3 := by norm_num at h5 ⊢; linarith
  rw [Real.logb, div_le_iff₀ hl2]
  nlinarith [mul_nonneg hw.le hl2']

/-- `ê_j² 2^j ≤ 4`. -/
private lemma sqrtChoice_ehat_sq (x0 j : ℕ) (hx : 24 ≤ x0) : ehat x0 j ^ 2 * 2 ^ j ≤ 4 := by
  have h := ehat_le x0 j hx
  have hab : (2:ℝ) ^ (1 - (j:ℝ) / 2) * (2:ℝ) ^ ((j:ℝ) / 2) = 2 := by
    rw [← Real.rpow_add (by norm_num), show 1 - (j:ℝ) / 2 + (j:ℝ) / 2 = 1 by ring, Real.rpow_one]
  have hb0 : (0:ℝ) < (2:ℝ) ^ ((j:ℝ) / 2) := by positivity
  have hb2 : ((2:ℝ) ^ ((j:ℝ) / 2)) ^ 2 = 2 ^ j := by
    rw [← Real.rpow_natCast ((2:ℝ) ^ ((j:ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
      show ((j:ℝ) / 2) * ((2:ℕ):ℝ) = ((j:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]
  have h1 : ehat x0 j * (2:ℝ) ^ ((j:ℝ) / 2) ≤ 2 := by
    have := mul_le_mul_of_nonneg_right h hb0.le
    linarith [hab]
  have h2 : (ehat x0 j * (2:ℝ) ^ ((j:ℝ) / 2)) ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (ehat_pos x0 j).le hb0.le) h1 2
  rw [mul_pow, hb2] at h2
  calc ehat x0 j ^ 2 * 2 ^ j ≤ 2 ^ 2 := h2
    _ = 4 := by norm_num

theorem sqrt_choice (C : ℝ) (hC : 1 ≤ C) (x0 : ℕ) (hx : 24 ≤ x0) (hC6 : 2 * C ≤ 2 ^ (6 * x0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ L B : ℝ, 1 ≤ B → B ≤ L →
      4 * L ≤ c * L / Real.sqrt (Real.logb 2 (2 + L / B)) ∨
      ∃ j : ℕ, (3 * ehat x0 j + 2 / (Khat x0 j : ℝ) ^ 2) * L + 8 * (Khat x0 j : ℝ) ^ 5 * B +
          Dhat x0 C j * phi (L + 4 * B * (Khat x0 j : ℝ) ^ 3 + 2) + 2 * Real.logb 2 (L + 1) ≤
        c * L / Real.sqrt (Real.logb 2 (2 + L / B)) := by
  classical
  refine ⟨20000 + 105 * (3 * (x0:ℝ) + 6) + 4 * (30 * (x0:ℝ) + 1), by positivity, ?_⟩
  intro L B hB hBL
  have hx0 : (24:ℝ) ≤ (x0:ℝ) := by exact_mod_cast hx
  have hL1 : 1 ≤ L := le_trans hB hBL
  have hL0 : 0 ≤ L := by linarith
  have hBpos : 0 < B := by linarith
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = L / B := ⟨_, rfl⟩
  rw [← hℓdef]
  have hℓ1 : 1 ≤ ℓ := by rw [hℓdef]; exact (one_le_div hBpos).mpr hBL
  have hℓL : ℓ ≤ L := by rw [hℓdef]; exact div_le_self hL0 hB
  have hℓB : ℓ * B = L := by rw [hℓdef]; exact div_mul_cancel₀ L hBpos.ne'
  have hℓpos : 0 < ℓ := by linarith
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = Real.logb 2 (2 + ℓ) := ⟨_, rfl⟩
  rw [← hΛdef]
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛdef, Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]
    linarith
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = Real.sqrt Λ := ⟨_, rfl⟩
  rw [← hSdef]
  have hS2 : S ^ 2 = Λ := by rw [hSdef]; exact Real.sq_sqrt (by linarith)
  have hS0 : 0 ≤ S := by rw [hSdef]; exact Real.sqrt_nonneg _
  have hS1 : 1 ≤ S := by nlinarith
  have hSpos : 0 < S := by linarith
  have hSΛ : S ≤ Λ := by nlinarith
  have h2le : (2:ℝ) ≤ (2:ℝ) ^ (30 * x0) := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (30 * x0) := pow_le_pow_right₀ (by norm_num) (by omega)
  by_cases hcase : ℓ < (2:ℝ) ^ (30 * x0)
  · -- brute force
    left
    rw [le_div_iff₀ hSpos]
    have hΛ30 : Λ ≤ 30 * (x0:ℝ) + 1 := by
      rw [hΛdef, Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
      have e : (2:ℝ) ^ (30 * (x0:ℝ) + 1) = 2 * 2 ^ (30 * x0) := by
        rw [show (30 * (x0:ℝ) + 1) = ((30 * x0 + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        ring
      rw [e]
      linarith
    have hS30 : S ≤ 30 * (x0:ℝ) + 1 := by linarith
    have hc : 4 * (30 * (x0:ℝ) + 1) ≤ 20000 + 105 * (3 * (x0:ℝ) + 6) + 4 * (30 * (x0:ℝ) + 1) := by
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hS30 hL0, mul_le_mul_of_nonneg_left hc hL0]
  · -- the level `j`
    right
    push_neg at hcase
    have hℓ2 : 2 ≤ ℓ := le_trans h2le hcase
    have hΛle : Λ ≤ 1 + Real.logb 2 ℓ := by
      rw [hΛdef]
      have h3 : Real.logb 2 (2 + ℓ) ≤ Real.logb 2 (2 * ℓ) :=
        (Real.logb_le_logb one_lt_two (by linarith) (by linarith)).mpr (by linarith)
      rw [Real.logb_mul (by norm_num) hℓpos.ne', Real.logb_self_eq_one one_lt_two] at h3
      linarith
    have hNat : ∀ m : ℕ, m < Khat x0 (m + 1) := by
      intro m
      rw [Khat_eq]
      have h1 : m < 2 ^ m := Nat.lt_two_pow_self
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (m + 1) ≤ x0 * 2 ^ (m + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have h4 := kk_lower x0 (m + 1)
      have h5 : kk x0 (m + 1) < 2 ^ kk x0 (m + 1) := Nat.lt_two_pow_self
      calc m < 2 ^ m := h1
        _ ≤ 2 ^ (m + 1) := h2
        _ ≤ x0 * 2 ^ (m + 1) := h3
        _ ≤ kk x0 (m + 1) := h4
        _ < 2 ^ kk x0 (m + 1) := h5
    have hex : ∃ m : ℕ, ℓ < ((Khat x0 (m + 1) : ℕ) : ℝ) ^ 30 := by
      refine ⟨⌈ℓ⌉₊, ?_⟩
      have hm : ℓ ≤ ((⌈ℓ⌉₊ : ℕ) : ℝ) := Nat.le_ceil ℓ
      have hn : ⌈ℓ⌉₊ < Khat x0 (⌈ℓ⌉₊ + 1) := hNat _
      have hn' : ((⌈ℓ⌉₊ : ℕ) : ℝ) < ((Khat x0 (⌈ℓ⌉₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hn
      have hK2 : 2 ≤ Khat x0 (⌈ℓ⌉₊ + 1) := two_le_Khat x0 _ (by omega)
      have hK2' : (2:ℝ) ≤ ((Khat x0 (⌈ℓ⌉₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hK2
      have hpow : ((Khat x0 (⌈ℓ⌉₊ + 1) : ℕ) : ℝ) ≤ ((Khat x0 (⌈ℓ⌉₊ + 1) : ℕ) : ℝ) ^ 30 :=
        le_self_pow₀ (by linarith) (by norm_num)
      linarith
    obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = Nat.find hex := ⟨_, rfl⟩
    have hjP : ℓ < ((Khat x0 (j + 1) : ℕ) : ℝ) ^ 30 := by
      rw [hjdef]; exact Nat.find_spec hex
    have hjK : ((Khat x0 j : ℕ) : ℝ) ^ 30 ≤ ℓ := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · have e0 : ((Khat x0 j : ℕ) : ℝ) = (2:ℝ) ^ x0 := by
          rw [h0]; simp [Khat]
        rw [e0, ← pow_mul, mul_comm]; exact hcase
      · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have hlt : i < Nat.find hex := by rw [← hjdef]; omega
        have hmin : ¬ (ℓ < ((Khat x0 (i + 1) : ℕ) : ℝ) ^ 30) := Nat.find_min hex hlt
        rw [hi]; push_neg at hmin; exact hmin
    refine ⟨j, ?_⟩
    -- the exponent facts
    have hk1 : 1 ≤ kk x0 j := by
      have hpos : 0 < x0 * 2 ^ j := Nat.mul_pos (by omega) (by positivity)
      exact le_trans hpos (kk_lower x0 j)
    have hk1R : (1:ℝ) ≤ (kk x0 j : ℝ) := by exact_mod_cast hk1
    have hkUp : (kk x0 j : ℝ) ≤ (3 * (x0:ℝ) + 6) * 2 ^ j := by
      have := kk_upper x0 j
      exact_mod_cast this
    have hkK : (kk x0 j : ℝ) + 1 ≤ ((Khat x0 j : ℕ) : ℝ) := by
      have h : kk x0 j < Khat x0 j := by rw [Khat_eq]; exact Nat.lt_two_pow_self
      have h' : kk x0 j + 1 ≤ Khat x0 j := h
      exact_mod_cast h'
    have hlam : Real.logb 2 ℓ < 300 * (kk x0 j : ℝ) := by
      have hPow : ℓ < (2:ℝ) ^ (kk x0 (j + 1) * 30) := by
        have := hjP
        rw [Khat_eq] at this
        push_cast at this
        rwa [← pow_mul] at this
      have hlam1 : Real.logb 2 ℓ < ((kk x0 (j + 1) * 30 : ℕ) : ℝ) := by
        rw [Real.logb_lt_iff_lt_rpow one_lt_two hℓpos, Real.rpow_natCast]
        exact hPow
      have hk2 : kk x0 (j + 1) * 30 ≤ 300 * kk x0 j := by
        have := kk_succ_le x0 j (by omega)
        omega
      have hk2R : ((kk x0 (j + 1) * 30 : ℕ) : ℝ) ≤ 300 * (kk x0 j : ℝ) := by
        exact_mod_cast hk2
      linarith
    set K : ℝ := ((Khat x0 j : ℕ) : ℝ) with hKdef
    have hK1 : 1 ≤ K := by linarith
    have hΛk : Λ ≤ 301 * (kk x0 j : ℝ) := by linarith
    have hS301 : S ≤ 301 * K := by linarith
    have hK6ℓ : K ^ 6 ≤ ℓ := le_trans (pow_le_pow_right₀ hK1 (by norm_num)) hjK
    have hK6t_aux : K ^ 6 ≤ ℓ := hK6ℓ
    -- the quantity `t = L^{1/4}`
    obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = Real.sqrt (Real.sqrt L) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [htdef]; exact Real.sqrt_nonneg _
    have ht2 : t ^ 2 = Real.sqrt L := by rw [htdef]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
    have hsL2 : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL0
    have ht4 : t ^ 4 = L := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = L := by rw [ht2, hsL2]
    have ht1 : 1 ≤ t := by
      by_contra h
      push_neg at h
      have h4 : t ^ 4 < 1 := pow_lt_one₀ ht0 h (by norm_num)
      linarith
    have htpos : 0 < t := by linarith
    have hK6t : K ^ 6 ≤ t := by
      have h1 : (K ^ 6) ^ 4 ≤ t ^ 4 := by
        rw [ht4, ← pow_mul]
        calc K ^ (6 * 4) ≤ K ^ 30 := pow_le_pow_right₀ hK1 (by norm_num)
          _ ≤ ℓ := hjK
          _ ≤ L := hℓL
      exact (pow_le_pow_iff_left₀ (by positivity) ht0 (by norm_num)).mp h1
    -- logarithm bounds
    have hLpos : 0 < L := by linarith
    have hlogℓ : Real.logb 2 ℓ ≤ 6 * t :=
      le_trans ((Real.logb_le_logb one_lt_two hℓpos hLpos).mpr hℓL)
        (sqrtChoice_logb_le hLpos htpos (by rw [ht4]))
    have hS7t : S ≤ 7 * t := by linarith
    have hlogL1 : Real.logb 2 (L + 1) ≤ 12 * t := by
      have := sqrtChoice_logb_le (y := L + 1) (w := 2 * t) (by linarith) (by linarith) (by
        rw [show (2 * t) ^ 4 = 16 * t ^ 4 by ring, ht4]; linarith)
      linarith
    have hlog7 : Real.logb 2 (7 * L + 2) ≤ 12 * t := by
      have := sqrtChoice_logb_le (y := 7 * L + 2) (w := 2 * t) (by linarith) (by linarith) (by
        rw [show (2 * t) ^ 4 = 16 * t ^ 4 by ring, ht4]; linarith)
      linarith
    -- the phi bound
    have hφ7 : phi (7 * L) ≤ 36 * t ^ 3 := by
      unfold phi
      have hs1 : Real.sqrt (7 * L) ≤ 3 * t ^ 2 := by
        rw [show 3 * t ^ 2 = Real.sqrt ((3 * t ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
        exact Real.sqrt_le_sqrt (by rw [show (3 * t ^ 2) ^ 2 = 9 * t ^ 4 by ring, ht4]; linarith)
      have hlogpos : 0 ≤ Real.logb 2 (7 * L + 2) := Real.logb_nonneg one_lt_two (by linarith)
      calc Real.sqrt (7 * L) * Real.logb 2 (7 * L + 2) ≤ (3 * t ^ 2) * (12 * t) :=
            mul_le_mul hs1 hlog7 hlogpos (by positivity)
        _ = 36 * t ^ 3 := by ring
    have hBK3 : B * K ^ 3 ≤ L := by
      have h1 : B * K ^ 3 ≤ B * K ^ 30 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK1 (by norm_num)) hBpos.le
      have h2 : B * K ^ 30 ≤ B * ℓ := mul_le_mul_of_nonneg_left hjK hBpos.le
      linarith [hℓB]
    have hBK3' : 0 ≤ B * K ^ 3 := by positivity
    have hΦ1 : 1 ≤ L + 4 * B * K ^ 3 + 2 := by linarith
    have hΦ7 : L + 4 * B * K ^ 3 + 2 ≤ 7 * L := by linarith
    have hφΦ : phi (L + 4 * B * K ^ 3 + 2) ≤ 36 * t ^ 3 :=
      le_trans (phi_mono hΦ1 hΦ7) hφ7
    have hφΦ0 : 0 ≤ phi (L + 4 * B * K ^ 3 + 2) := phi_nonneg (by linarith)
    have hD : Dhat x0 C j ≤ K ^ 5 := Dhat_le x0 C hx hC hC6 j
    -- E1: the `ê_j` term
    have hE1 : ehat x0 j * S ≤ 35 * (3 * (x0:ℝ) + 6) := by
      have hkey1 : ehat x0 j ^ 2 * (kk x0 j : ℝ) ≤ (3 * (x0:ℝ) + 6) * 4 := by
        have hb := sqrtChoice_ehat_sq x0 j hx
        have he0 : 0 ≤ ehat x0 j ^ 2 := sq_nonneg _
        have h1 : ehat x0 j ^ 2 * (kk x0 j : ℝ) ≤ ehat x0 j ^ 2 * ((3 * (x0:ℝ) + 6) * 2 ^ j) :=
          mul_le_mul_of_nonneg_left hkUp he0
        calc ehat x0 j ^ 2 * (kk x0 j : ℝ) ≤ ehat x0 j ^ 2 * ((3 * (x0:ℝ) + 6) * 2 ^ j) := h1
          _ = (3 * (x0:ℝ) + 6) * (ehat x0 j ^ 2 * 2 ^ j) := by ring
          _ ≤ (3 * (x0:ℝ) + 6) * 4 :=
            mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 3 * (x0:ℝ) + 6 by linarith)
      have hsq' : (ehat x0 j * S) ^ 2 ≤ 1204 * (3 * (x0:ℝ) + 6) := by
        calc (ehat x0 j * S) ^ 2 = ehat x0 j ^ 2 * Λ := by rw [mul_pow, hS2]
          _ ≤ ehat x0 j ^ 2 * (301 * (kk x0 j : ℝ)) := mul_le_mul_of_nonneg_left hΛk (sq_nonneg _)
          _ = 301 * (ehat x0 j ^ 2 * (kk x0 j : ℝ)) := by ring
          _ ≤ 301 * ((3 * (x0:ℝ) + 6) * 4) := by linarith [hkey1]
          _ = 1204 * (3 * (x0:ℝ) + 6) := by ring
      have hM0 : (0:ℝ) ≤ 35 * (3 * (x0:ℝ) + 6) := by linarith
      have hM : 1204 * (3 * (x0:ℝ) + 6) ≤ (35 * (3 * (x0:ℝ) + 6)) ^ 2 := by
        have hq : (1:ℝ) ≤ 3 * (x0:ℝ) + 6 := by linarith
        have e : (35 * (3 * (x0:ℝ) + 6)) ^ 2 = 1225 * (3 * (x0:ℝ) + 6) * (3 * (x0:ℝ) + 6) := by ring
        rw [e]
        linarith [mul_le_mul_of_nonneg_left hq (show (0:ℝ) ≤ 1225 * (3 * (x0:ℝ) + 6) by linarith)]
      have hX0 : 0 ≤ ehat x0 j * S := mul_nonneg (ehat_pos x0 j).le hS0
      exact (pow_le_pow_iff_left₀ hX0 hM0 (by norm_num)).mp (le_trans hsq' hM)
    -- E2: the `2/K²` term
    have hKK : K ≤ K ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith) hK1
    have hE2 : 2 / K ^ 2 * S ≤ 602 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    -- E3: the `K⁵B` term
    have hK5S6 : K ^ 5 * S ≤ 301 * K ^ 6 := by
      calc K ^ 5 * S ≤ K ^ 5 * (301 * K) := mul_le_mul_of_nonneg_left hS301 (by positivity)
        _ = 301 * K ^ 6 := by ring
    have hK5Sℓ : K ^ 5 * S ≤ 301 * ℓ := by linarith
    have hE3 : 8 * (K ^ 5 * S) * B ≤ 2408 * L := by
      have := mul_le_mul_of_nonneg_right hK5Sℓ hBpos.le
      linarith [hℓB]
    -- E4: the `D̂ φ` term
    have hK5S' : K ^ 5 * S ≤ 301 * t := by linarith
    have hE4 : Dhat x0 C j * phi (L + 4 * B * K ^ 3 + 2) * S ≤ 10836 * L := by
      have h1 : Dhat x0 C j * phi (L + 4 * B * K ^ 3 + 2) * S ≤
          (K ^ 5 * S) * phi (L + 4 * B * K ^ 3 + 2) := by
        have := mul_le_mul_of_nonneg_right hD hφΦ0
        calc Dhat x0 C j * phi (L + 4 * B * K ^ 3 + 2) * S
            ≤ (K ^ 5 * phi (L + 4 * B * K ^ 3 + 2)) * S := mul_le_mul_of_nonneg_right this hS0
          _ = (K ^ 5 * S) * phi (L + 4 * B * K ^ 3 + 2) := by ring
      have h2 : (K ^ 5 * S) * phi (L + 4 * B * K ^ 3 + 2) ≤ (301 * t) * (36 * t ^ 3) :=
        mul_le_mul hK5S' hφΦ hφΦ0 (by positivity)
      have h3 : (301 * t) * (36 * t ^ 3) = 10836 * L := by rw [← ht4]; ring
      linarith
    -- E5: the `log₂(L+1)` term
    have hE5 : 2 * Real.logb 2 (L + 1) * S ≤ 168 * L := by
      have h1 : Real.logb 2 (L + 1) * S ≤ (12 * t) * (7 * t) :=
        mul_le_mul hlogL1 hS7t hS0 (by positivity)
      have h2 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
      linarith
    -- assemble
    have hE1' : 3 * ehat x0 j * L * S ≤ 105 * (3 * (x0:ℝ) + 6) * L := by
      linarith [mul_le_mul_of_nonneg_left hE1 hL0]
    have hE2' : 2 / K ^ 2 * L * S ≤ 602 * L := by
      linarith [mul_le_mul_of_nonneg_left hE2 hL0]
    have hE3' : 8 * K ^ 5 * B * S ≤ 2408 * L := by linarith [hE3]
    have hE4' : Dhat x0 C j * phi (L + 4 * B * K ^ 3 + 2) * S ≤ 10836 * L := hE4
    have hE5' : 2 * Real.logb 2 (L + 1) * S ≤ 168 * L := hE5
    rw [le_div_iff₀ hSpos]
    have hc : (105 * (3 * (x0:ℝ) + 6) + 14014) * L ≤
        (20000 + 105 * (3 * (x0:ℝ) + 6) + 4 * (30 * (x0:ℝ) + 1)) * L :=
      mul_le_mul_of_nonneg_right (by linarith) hL0
    linarith [hE1', hE2', hE3', hE4', hE5', hc]

end RingCSP.Rcsp
