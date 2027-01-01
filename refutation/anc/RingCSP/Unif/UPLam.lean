module

public import RingCSP.Unif.UPDefs
public import RingCSP.Unif.UZFinal
public import RingCSP.Unif.UZSeq
public import RingCSP.Unif.UZGen
public import RingCSP.Unif.UPathDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg Groundwork

/-! ### Copies of the Z06 helpers (UZFinal) -/

private theorem UPLam_F_len (c1 x0 : ℕ) (sd : SData) :
    ((progU c1 x0 sd).length : ℝ) ≤ 2 * (uwz c1 (top x0 sd) : ℝ) := by
  unfold progU uwz
  rw [emitF_length]
  have := (uTree c1).ulen_succ_le_uwork ((uTree c1).height (top x0 sd)) (top x0 sd)
  exact_mod_cast (by omega)

private theorem UPLam_F_bf (c1 : ℕ) (S : Shape) :
    uwz c1 (.bfAll (sdata S)) = 1 + (∏ x, S.dom x) * (1 + S.m) := by
  simp [uwz, UTree.uwork, uTree, UNode.height, UNode.kind, UNode.arity, UNode.child, sdata,
    List.prod_ofFn]

/-- The exponent constant. -/
private noncomputable def UPLam_F_c (x0 : ℕ) : ℝ :=
  30000 + 105 * (3 * (x0:ℝ) + 6) + 5 * (30 * (x0:ℝ) + 1)

private lemma UPLam_F_c_pos (x0 : ℕ) : 0 < UPLam_F_c x0 := by
  unfold UPLam_F_c; positivity

/-- `log₂ y ≤ 6 w` when `0 < y ≤ w⁴` and `w > 0`. -/
private lemma UPLam_F_logb_le {y w : ℝ} (hy : 0 < y) (hw : 0 < w) (h : y ≤ w ^ 4) :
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
private lemma UPLam_F_ehat_sq (x0 j : ℕ) (hx : 24 ≤ x0) : ehat x0 j ^ 2 * 2 ^ j ≤ 4 := by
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

/-- Brute force: `5 L ≤ c L / √log₂(2 + L/B)` when `L/B < 2^{30 x0}`. -/
private lemma UPLam_F_brute (x0 : ℕ) (hx : 1 ≤ x0) (L B : ℝ) (hB : 1 ≤ B) (hBL : B ≤ L)
    (hcase : L / B < (2:ℝ) ^ (30 * x0)) :
    5 * L ≤ UPLam_F_c x0 * L / Real.sqrt (Real.logb 2 (2 + L / B)) := by
  have hL1 : 1 ≤ L := le_trans hB hBL
  have hL0 : 0 ≤ L := by linarith
  have hBpos : 0 < B := by linarith
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = L / B := ⟨_, rfl⟩
  rw [← hℓdef] at hcase ⊢
  have hℓ1 : 1 ≤ ℓ := by rw [hℓdef]; exact (one_le_div hBpos).mpr hBL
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
  have hc : 5 * (30 * (x0:ℝ) + 1) ≤ UPLam_F_c x0 := by
    unfold UPLam_F_c; have : (0:ℝ) ≤ x0 := Nat.cast_nonneg _; linarith
  nlinarith [mul_le_mul_of_nonneg_left hS30 hL0, mul_le_mul_of_nonneg_left hc hL0]

/-- The level `j` (a copy of `sqrt_choice`'s second case for the given `j`, with the scan term
`2 K̂_j^7` added). -/
private lemma UPLam_F_level (C : ℝ) (hC : 1 ≤ C) (x0 : ℕ) (hx : 24 ≤ x0)
    (hC6 : 2 * C ≤ 2 ^ (6 * x0)) (L B : ℝ) (hB : 1 ≤ B) (hBL : B ≤ L) (j : ℕ)
    (hjK : ((Khat x0 j : ℕ) : ℝ) ^ 30 ≤ L / B)
    (hjP : L / B < ((Khat x0 (j + 1) : ℕ) : ℝ) ^ 30) :
    (3 * ehat x0 j + 2 / (Khat x0 j : ℝ) ^ 2) * L + 8 * (Khat x0 j : ℝ) ^ 5 * B +
        Dhat x0 C j * phi (L + 4 * B * (Khat x0 j : ℝ) ^ 3 + 2) + 2 * Real.logb 2 (L + 1) +
        2 * (Khat x0 j : ℝ) ^ 7 ≤
      UPLam_F_c x0 * L / Real.sqrt (Real.logb 2 (2 + L / B)) := by
  have hx0 : (24:ℝ) ≤ (x0:ℝ) := by exact_mod_cast hx
  have hL1 : 1 ≤ L := le_trans hB hBL
  have hL0 : 0 ≤ L := by linarith
  have hBpos : 0 < B := by linarith
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = L / B := ⟨_, rfl⟩
  rw [← hℓdef] at hjK hjP ⊢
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
  have hK2 : 2 ≤ Khat x0 j := two_le_Khat x0 j (by omega)
  have hK2R : (2:ℝ) ≤ ((Khat x0 j : ℕ) : ℝ) := by exact_mod_cast hK2
  have hℓ2 : 2 ≤ ℓ := by
    have : ((Khat x0 j : ℕ) : ℝ) ≤ ((Khat x0 j : ℕ) : ℝ) ^ 30 :=
      le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hΛle : Λ ≤ 1 + Real.logb 2 ℓ := by
    rw [hΛdef]
    have h3 : Real.logb 2 (2 + ℓ) ≤ Real.logb 2 (2 * ℓ) :=
      (Real.logb_le_logb one_lt_two (by linarith) (by linarith)).mpr (by linarith)
    rw [Real.logb_mul (by norm_num) hℓpos.ne', Real.logb_self_eq_one one_lt_two] at h3
    linarith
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
  have hLpos : 0 < L := by linarith
  have hlogℓ : Real.logb 2 ℓ ≤ 6 * t :=
    le_trans ((Real.logb_le_logb one_lt_two hℓpos hLpos).mpr hℓL)
      (UPLam_F_logb_le hLpos htpos (by rw [ht4]))
  have hS7t : S ≤ 7 * t := by linarith
  have hlogL1 : Real.logb 2 (L + 1) ≤ 12 * t := by
    have := UPLam_F_logb_le (y := L + 1) (w := 2 * t) (by linarith) (by linarith) (by
      rw [show (2 * t) ^ 4 = 16 * t ^ 4 by ring, ht4]; linarith)
    linarith
  have hlog7 : Real.logb 2 (7 * L + 2) ≤ 12 * t := by
    have := UPLam_F_logb_le (y := 7 * L + 2) (w := 2 * t) (by linarith) (by linarith) (by
      rw [show (2 * t) ^ 4 = 16 * t ^ 4 by ring, ht4]; linarith)
    linarith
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
  have hE1 : ehat x0 j * S ≤ 35 * (3 * (x0:ℝ) + 6) := by
    have hkey1 : ehat x0 j ^ 2 * (kk x0 j : ℝ) ≤ (3 * (x0:ℝ) + 6) * 4 := by
      have hb := UPLam_F_ehat_sq x0 j hx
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
  have hKK : K ≤ K ^ 2 := by
    rw [pow_two]; exact le_mul_of_one_le_left (by linarith) hK1
  have hE2 : 2 / K ^ 2 * S ≤ 602 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hK5S6 : K ^ 5 * S ≤ 301 * K ^ 6 := by
    calc K ^ 5 * S ≤ K ^ 5 * (301 * K) := mul_le_mul_of_nonneg_left hS301 (by positivity)
      _ = 301 * K ^ 6 := by ring
  have hK5Sℓ : K ^ 5 * S ≤ 301 * ℓ := by linarith
  have hE3 : 8 * (K ^ 5 * S) * B ≤ 2408 * L := by
    have := mul_le_mul_of_nonneg_right hK5Sℓ hBpos.le
    linarith [hℓB]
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
  have hE5 : 2 * Real.logb 2 (L + 1) * S ≤ 168 * L := by
    have h1 : Real.logb 2 (L + 1) * S ≤ (12 * t) * (7 * t) :=
      mul_le_mul hlogL1 hS7t hS0 (by positivity)
    have h2 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
    linarith
  -- E6: the scan term `2 K^7`
  have hE6 : 2 * K ^ 7 * S ≤ 602 * L := by
    have h1 : K ^ 7 * S ≤ K ^ 7 * (301 * K) := mul_le_mul_of_nonneg_left hS301 (by positivity)
    have h2 : K ^ 8 ≤ K ^ 30 := pow_le_pow_right₀ hK1 (by norm_num)
    have h3 : K ^ 7 * (301 * K) = 301 * K ^ 8 := by ring
    linarith
  have hE1' : 3 * ehat x0 j * L * S ≤ 105 * (3 * (x0:ℝ) + 6) * L := by
    linarith [mul_le_mul_of_nonneg_left hE1 hL0]
  have hE2' : 2 / K ^ 2 * L * S ≤ 602 * L := by
    linarith [mul_le_mul_of_nonneg_left hE2 hL0]
  have hE3' : 8 * K ^ 5 * B * S ≤ 2408 * L := by linarith [hE3]
  rw [le_div_iff₀ hSpos]
  have hc : (105 * (3 * (x0:ℝ) + 6) + 15000) * L ≤ UPLam_F_c x0 * L := by
    unfold UPLam_F_c
    exact mul_le_mul_of_nonneg_right (by linarith) hL0
  linarith [hE1', hE2', hE3', hE4, hE5, hE6, hc]

private lemma UPLam_F_one_le_maxWidth (S : Shape) (hS : S.Reduced) : 1 ≤ S.maxWidth := by
  have hc0 : 1 ≤ S.cwidth ⟨0, hS.1⟩ := by
    obtain ⟨x, hx⟩ := hS.2.1 ⟨0, hS.1⟩
    exact (RingCSP.one_le_width (hS.2.2.1 x)).trans
      (Finset.single_le_sum (fun y _ => RingCSP.width_nonneg y) hx)
  have hbdd : BddAbove (Set.range S.cwidth) := (Set.finite_range _).bddAbove
  unfold Shape.maxWidth
  exact hc0.trans (le_ciSup hbdd _)

private lemma UPLam_F_maxWidth_le_totalWidth (S : Shape) (hS : S.Reduced) :
    S.maxWidth ≤ S.totalWidth := by
  have : Nonempty (Fin S.m) := ⟨⟨0, hS.1⟩⟩
  unfold Shape.maxWidth
  apply ciSup_le
  intro c
  exact Finset.single_le_sum (fun d _ => Finset.sum_nonneg (fun y _ => RingCSP.width_nonneg y))
    (Finset.mem_univ c)

private lemma UPLam_F_K_ge (x0 j : ℕ) (hx : 24 ≤ x0) : 256 ≤ Khat x0 j := by
  rw [Khat_eq]
  have h1 : x0 * 2 ^ j ≤ kk x0 j := kk_lower x0 j
  have h2 : 24 ≤ x0 * 2 ^ j := le_trans hx (Nat.le_mul_of_pos_right _ (by positivity))
  calc 256 = 2 ^ 8 := by norm_num
    _ ≤ 2 ^ kk x0 j := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma UPLam_F_x0_bound (C : ℝ) (c₀ : ℕ) :
    2 * C ≤ (2:ℝ) ^ (6 * (c₀ + 24 + ⌈C⌉₊)) := by
  set x0 := c₀ + 24 + ⌈C⌉₊ with hx0
  have hceil : C ≤ (x0 : ℝ) := by
    have h1 := Nat.le_ceil C
    have h2 : (⌈C⌉₊ : ℝ) ≤ (x0 : ℝ) := by
      rw [hx0]; push_cast; linarith [(Nat.cast_nonneg c₀ : (0:ℝ) ≤ c₀)]
    linarith
  have hlt : x0 < 2 ^ x0 := Nat.lt_two_pow_self
  have h2 : 2 ^ (x0 + 1) ≤ 2 ^ (6 * x0) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN : 2 * x0 < 2 ^ (6 * x0) := by
    have : 2 * x0 < 2 ^ (x0 + 1) := by rw [pow_succ]; omega
    omega
  have hNR : (2 * x0 : ℝ) < ((2 ^ (6 * x0) : ℕ) : ℝ) := by exact_mod_cast hN
  push_cast at hNR
  linarith

/-- `K^{K^6} + 1 ≤ 2^{K^7 + 1}`. -/
private lemma UPLam_F_scan (K : ℕ) : K ^ (K ^ 6) + 1 ≤ 2 ^ (K ^ 7 + 1) := by
  have h1 : K ^ (K ^ 6) ≤ 2 ^ (K ^ 7) := by
    calc K ^ (K ^ 6) ≤ (2 ^ K) ^ (K ^ 6) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (K ^ 7) := by rw [← pow_mul]; ring_nf
  have h2 : 1 ≤ 2 ^ (K ^ 7) := Nat.one_le_two_pow
  have h3 : 2 ^ (K ^ 7 + 1) = 2 * 2 ^ (K ^ 7) := by ring
  omega

private lemma UPLam_F_two_mul (A : ℝ) : 2 * (2:ℝ) ^ A = (2:ℝ) ^ (A + 1) := by
  rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring

/-- `2^a + 2^b ≤ 2^{a+b+1}` for `a, b ≥ 0`. -/
private lemma UPLam_F_add_rpow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2:ℝ) ^ a + (2:ℝ) ^ b ≤ (2:ℝ) ^ (a + b + 1) := by
  have h1 : (2:ℝ) ^ a ≤ (2:ℝ) ^ (a + b) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2:ℝ) ^ b ≤ (2:ℝ) ^ (a + b) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_add (by norm_num), Real.rpow_one]
  linarith

/-! ### Copies of the Z04 helpers (UZGen) -/

private theorem UPLam_G_Khat_pos (x0 : ℕ) : ∀ j, 1 ≤ Khat x0 j
  | 0 => Nat.one_le_two_pow
  | j + 1 => by
    simp only [Khat]
    exact Nat.one_le_pow _ _ (Nat.mul_pos (by positivity) (UPLam_G_Khat_pos x0 j))

private theorem UPLam_G_groupMap_lt (g K k a : ℕ) (hK : 1 ≤ K) (ha : a < g) :
    groupMap g K k a < K := by
  have h := mrDigit_lt (List.replicate g K) k a (by simp [ha]; omega)
  simpa [groupMap, ha] using h

private theorem UPLam_G_d_pos (S : Shape) (x : ℕ) : 1 ≤ (sdata S).d x := by
  unfold SData.d sdata
  by_cases hx : x < S.n
  · rw [List.getD_eq_getElem _ _ (by simpa using hx)]
    simp only [List.getElem_ofFn]
    exact S.dom_pos _
  · rw [List.getD_eq_default _ _ (by simpa using hx)]

private theorem UPLam_G_edgeS_pos (S : Shape) (a b : ℕ) : 1 ≤ edgeS (sdata S) a b := by
  unfold edgeS
  refine List.prod_pos (R := ℕ) fun x hx => ?_
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
  exact UPLam_G_d_pos S y

private theorem UPLam_G_cdProd_pos (N : ℕ) (d : ℕ → ℕ → ℕ) (hd : ∀ a b, 1 ≤ d a b) (μ : ℕ → ℕ)
    (A B : ℕ) : 1 ≤ (shapeCG N d).cdProd μ A B := by
  unfold CG.cdProd
  refine List.prod_pos (R := ℕ) fun x hx => ?_
  obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
  exact hd _ _

private theorem UPLam_G_sum_erase (g : ℕ) (f : ℕ → ℕ → ℝ) (a : Fin g) :
    ∑ b ∈ (Finset.range g).erase a.1, f a b = ∑ b ∈ Finset.univ.erase a, f a b := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_range.2 a.2), Finset.sum_erase_eq_sub (Finset.mem_univ a),
    Fin.sum_univ_eq_sum_range (fun b => f a b)]

private theorem UPLam_G_sum_fin (g : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ Finset.range g, ∑ b ∈ (Finset.range g).erase a, f a b =
      ∑ a : Fin g, ∑ b ∈ Finset.univ.erase a, f a b := by
  rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ (Finset.range g).erase a, f a b)]
  exact Finset.sum_congr rfl fun a _ => UPLam_G_sum_erase g f a

private theorem UPLam_G_bridge (S : Shape) (g : ℕ) (hg : 0 < g) (N : ℕ) (hN : N = S.m)
    (d : ℕ → ℕ → ℕ)
    (hd : ∀ a b : Fin S.m, a < b → d a b = Fintype.card ((RT.rtGI S).D s(a, b)))
    (μ : ℕ → ℕ) (hμ : ∀ c : Fin S.m, μ c = (RT.blockOf S g hg c).val)
    (hμN : ∀ a < N, μ a < g) (A B : Fin g) :
    (shapeCG N d).cdProd μ A B =
      Fintype.card (((RT.rtGI S).merge (RT.blockOf S g hg)).D s(A, B)) := by
  subst hN
  refine (CG.cmerge_d_card (shapeCG S.m d) g μ hμN A B).trans ?_
  have hπ : ∀ e : Sym2 (Fin S.m),
      e.map (fun a : Fin S.m => (⟨μ a, hμN a a.2⟩ : Fin g)) = e.map (RT.blockOf S g hg) := fun e => by
    congr 1; exact funext fun a => Fin.ext (hμ a)
  erw [GI.card_merge_D, GI.card_merge_D]
  show ∏ e : {e : {e : Sym2 (Fin S.m) // ¬ e.IsDiag} //
      e.1.map (fun a : Fin S.m => (⟨μ a, hμN a a.2⟩ : Fin g)) = s(A, B)},
      Fintype.card (Fin (toSym2 S.m d e.1.1)) =
    ∏ e : {e : {e : Sym2 (RT.rtGI S).ι // ¬ e.IsDiag} // e.1.map (RT.blockOf S g hg) = s(A, B)},
      Fintype.card ((RT.rtGI S).D e.1.1)
  refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun e => by rw [hπ]) _ _ fun x => ?_
  obtain ⟨⟨e, he⟩, _⟩ := x
  induction e using Sym2.ind with
  | h a b =>
    show Fintype.card (Fin (toSym2 S.m d s(a, b))) = Fintype.card ((RT.rtGI S).D s(a, b))
    rw [Fintype.card_fin]
    show d (min a.1 b.1) (max a.1 b.1) = _
    have hab : a ≠ b := fun h => he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    rcases lt_or_gt_of_ne hab with h | h
    · rw [min_eq_left (Fin.lt_def.1 h).le, max_eq_right (Fin.lt_def.1 h).le]
      exact hd a b h
    · rw [min_eq_right (Fin.lt_def.1 h).le, max_eq_left (Fin.lt_def.1 h).le, hd b a h]
      exact congrArg (fun e => Fintype.card ((RT.rtGI S).D e)) Sym2.eq_swap

private theorem UPLam_G_cProd_le (S : Shape) (c : Fin S.m) :
    cProd (sdata S) c ≤ ⌈(2 : ℝ) ^ S.maxWidth⌉₊ := by
  rw [cProd_card]
  have hA : Fintype.card (S.Assign (S.scope c)) = ∏ x ∈ S.scope c, S.dom x := by
    simp only [Shape.Assign, Fintype.card_pi, Fintype.card_fin]
    exact Finset.prod_coe_sort (S.scope c) (fun x => S.dom x)
  have hAr : (Fintype.card (S.Assign (S.scope c)) : ℝ) = (2 : ℝ) ^ S.cwidth c := by
    rw [hA, Shape.cwidth, Real.rpow_sum_of_pos (by norm_num)]
    push_cast
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Shape.width, Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast S.dom_pos x)]
  have h2 : (2 : ℝ) ^ S.cwidth c ≤ 2 ^ S.maxWidth :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_ciSup (Set.finite_range _).bddAbove c)
  have h3 : (Fintype.card (S.Assign (S.scope c)) : ℝ) ≤ ⌈(2 : ℝ) ^ S.maxWidth⌉₊ := by
    rw [hAr]; exact h2.trans (Nat.le_ceil _)
  exact_mod_cast h3

private theorem UPLam_G_ksU (x0 j : ℕ) : ksU x0 j = (Khat x0 j, ghat x0 j) :: (ksU x0 j).tail := by
  simp [ksU, List.range_succ]

/-- Z04's proof, keeping the data: `λ`, `t` and the candidate `k₀` of the root of level `j`. -/
private theorem UPLam_root (c1 x0 j : ℕ) (S : Shape) (hS : S.Reduced) :
    ∃ lam t : ℕ, 1 ≤ lam ∧ (∀ e D : ℝ, costS (Khat x0 j) e D lam t =
        generalCostG (Khat x0 j) e D S.totalWidth S.maxWidth S.m) ∧
      ∃ k₀ < Khat x0 j ^ (Khat x0 j ^ 6), ∀ k' < Khat x0 j ^ (Khat x0 j ^ 6),
        (genFrameU (sdata S) (Khat x0 j) k').score ≤ (genFrameU (sdata S) (Khat x0 j) k₀).score →
        (∀ a b, a < b → b < (genFrameU (sdata S) (Khat x0 j) k').K →
          1 ≤ (genFrameU (sdata S) (Khat x0 j) k').d a b ∧
            (genFrameU (sdata S) (Khat x0 j) k').d a b ≤ 2 ^ lam) ∧
        (∀ A z, A < (genFrameU (sdata S) (Khat x0 j) k').K →
          uwz c1 (UNode.oracleNode [genFrameU (sdata S) (Khat x0 j) k'] A z) ≤ t) := by
  set K := Khat x0 j with hKdef
  have hK : 1 ≤ K := UPLam_G_Khat_pos x0 j
  set g := K ^ 6 with hgdef
  have hg : 0 < g := pow_pos (by omega) 6
  set sd := sdata S with hsd
  set L := S.totalWidth
  set B := S.maxWidth
  have hN : sd.sc.length = S.m := by simp [hsd, sdata]
  set Dl := (shapeCG sd.sc.length (edgeS sd)).cdProd (blockS g sd) with hDl
  have hLine : ∀ k, (genFrameU sd K k).lineD = Dl := fun k => by
    show (shapeCG sd.sc.length (edgeS sd)).cdProd
      (blockS (listOf (K ^ 6) (groupMap (K ^ 6) K k)).length sd) = Dl
    simp [listOf, hDl, hgdef]
  have hbr : ∀ A B : Fin g, Dl A B =
      Fintype.card (((RT.rtGI S).merge (RT.blockOf S g hg)).D s(A, B)) :=
    UPLam_G_bridge S g hg _ hN (edgeS sd) (fun a b hab => edgeS_card S a b (ne_of_lt hab))
      (blockS g sd) (fun c => blockS_eq_blockOf S hS g hg c) (fun a _ => blockS_lt g hg sd a)
  have hbr2 : ∀ a b : Fin g, Dl (min a.1 b.1) (max a.1 b.1) =
      Fintype.card (((RT.rtGI S).merge (RT.blockOf S g hg)).D s(a, b)) := by
    intro a b
    rcases le_total a b with h | h
    · rw [min_eq_left (Fin.le_def.1 h), max_eq_right (Fin.le_def.1 h)]
      exact hbr a b
    · rw [min_eq_right (Fin.le_def.1 h), max_eq_left (Fin.le_def.1 h), hbr b a]
      exact congrArg (fun E => Fintype.card (((RT.rtGI S).merge (RT.blockOf S g hg)).D E))
        Sym2.eq_swap
  have hDpos : ∀ a b, 1 ≤ Dl a b :=
    UPLam_G_cdProd_pos _ _ (UPLam_G_edgeS_pos S) _
  have hW : ∑ a ∈ Finset.range g, ∑ b ∈ (Finset.range g).erase a,
      Real.logb 2 (Dl (min a b) (max a b)) ≤ 2 * L := by
    rw [UPLam_G_sum_fin g (fun a b => Real.logb 2 (Dl (min a b) (max a b)))]
    simp only [hbr2]
    exact RT.blocks_W S g hg hS
  have hP : ∀ a < g, ∑ b ∈ (Finset.range g).erase a,
      Real.logb 2 (Dl (min a b) (max a b)) ≤ 2 * tau L B g := by
    intro a ha
    rw [UPLam_G_sum_erase g (fun a b => Real.logb 2 (Dl (min a b) (max a b))) ⟨a, ha⟩]
    have h' : ∀ b : Fin g, Dl (min a b.1) (max a b.1) =
        Fintype.card (((RT.rtGI S).merge (RT.blockOf S g hg)).D s(⟨a, ha⟩, b)) :=
      fun b => hbr2 ⟨a, ha⟩ b
    simp only [h']
    exact RT.blocks_P S g hg hS ⟨a, ha⟩
  obtain ⟨k, -, hks⟩ := exists_good_grouping g K hK Dl (fun a b _ _ => hDpos a b) _ _ hW hP
  set lam := gLam K (2 * L) (2 * tau L B g) g with hlam
  obtain ⟨k₀, hk₀, hk₀s⟩ := exists_gen_candidate sd K hK (groupMap g K k)
    (fun a ha => UPLam_G_groupMap_lt g K k a hK ha)
  rw [hLine 0] at hk₀s
  have hk₀score : (genFrameU sd K k₀).score ≤ 2 ^ lam := hk₀s ▸ hks
  refine ⟨lam, gT lam g (t2 L B g S.m), le_max_left _ _, fun e D => rfl, k₀, hk₀, ?_⟩
  intro k' _ hsk
  have hscore : (genFrameU sd K k').score ≤ 2 ^ lam := hsk.trans hk₀score
  set fr := genFrameU sd K k' with hfr
  have hfrK : fr.K = K := rfl
  have hfrg : fr.g = g := by simp [hfr, genFrameU, UFrame.g, UFrame.pi, listOf, hgdef]
  have hfrD : fr.lineD = Dl := hLine k'
  have hmemN : ∀ a v, v ∈ members fr.bN fr.mu a → v < S.m := by
    intro a v hv
    have := (List.mem_filter.1 hv).1
    rw [List.mem_range] at this
    rw [← hN]; exact this
  have hmemL : ∀ a, (members fr.bN fr.mu a).length ≤ S.m := by
    intro a
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_range]; exact hN.le
  have hline : ∀ a w, a < g → uwz c1 (.lineSum fr [] a w) ≤ t2 L B g S.m := by
    intro a w ha
    refine (uwz_lineSum_le c1 fr [] a w (1 + ⌈(2 : ℝ) ^ B⌉₊) ?_).trans ?_
    · intro v w' hv
      show uwz c1 (.rtSumS sd v w') ≤ _
      rw [uwz_rtSumS]
      have := UPLam_G_cProd_le S ⟨v, hmemN a v hv⟩
      exact Nat.add_le_add_left this 1
    · have hd : fr.lineD a a ≤ ⌈(2 : ℝ) ^ tau L B g⌉₊ := by
        rw [hfrD]
        have h1 := hbr ⟨a, ha⟩ ⟨a, ha⟩
        have h2 := RT.bk_innerAsg_card_le S g hg hS ⟨a, ha⟩
        erw [GI.card_innerAsg] at h2
        erw [GI.card_merge_D] at h1
        rw [h1]; exact h2
      have hm := hmemL a
      unfold t2 t1
      generalize fr.lineD a a = DA at hd ⊢
      generalize (members fr.bN fr.mu a).length = M at hm ⊢
      generalize ⌈(2 : ℝ) ^ tau L B g⌉₊ = C at hd ⊢
      generalize ⌈(2 : ℝ) ^ B⌉₊ = C'
      have h5 : 1 + M * (1 + C') ≤ S.m * (2 * C' + 1 + 1) + 2 := by
        have : M * (1 + C') ≤ S.m * (1 + C') := Nat.mul_le_mul_right _ hm
        nlinarith
      have h6 : DA * (1 + M * (1 + C')) ≤ C * (S.m * (2 * C' + 1 + 1) + 2) :=
        Nat.mul_le_mul hd h5
      omega
  refine ⟨?_, ?_⟩
  · intro a b hab hb
    refine ⟨?_, (d_le_of_score fr lam hscore a b (by omega) hb).1 (ne_of_lt hab)⟩
    show 1 ≤ (shapeCG fr.g fr.lineD).cdProd fr.piF a b
    exact UPLam_G_cdProd_pos _ _ (fun a b => hfrD ▸ hDpos a b) _ _ _
  · intro A z hA'
    show uwz c1 (.classSum fr [] A z) ≤ _
    refine (uwz_classSum_le c1 fr [] A z (t2 L B g S.m) fun a w ha => ?_).trans ?_
    · have := (List.mem_filter.1 ha).1
      rw [List.mem_range, hfrg] at this
      exact hline a w this
    · have hdiag := (d_le_of_score fr lam hscore A A hA' hA').2 rfl
      have hmem : (members fr.g fr.piF A).length ≤ g := by
        refine (List.length_filter_le _ _).trans ?_
        rw [List.length_range, hfrg]
      unfold gT
      generalize ⌈(2 : ℝ) ^ ((lam : ℝ) / 2)⌉₊ = c at hdiag ⊢
      generalize fr.d A A = dA at hdiag ⊢
      generalize (members fr.g fr.piF A).length = M at hmem ⊢
      generalize t2 L B g S.m = R
      have h1 : dA * (1 + M * R) ≤ c * (1 + g * R) :=
        Nat.mul_le_mul hdiag (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmem) 1)
      nlinarith [Nat.zero_le (c * g * R), Nat.zero_le (c * g), Nat.zero_le c]

/-- Z06's proof for a given sequence constant `C`, also bounding `generalCostG`. -/
private theorem UPLam_final (c1 : ℕ) (C : ℝ) (hC1 : 1 ≤ C) (x₁ : ℕ)
    (hseq : ∀ x0, x₁ ≤ x0 → ∀ j, ZAch c1 x0 j (ehat x0 j) (Dhat x0 C j)) :
    ∃ x0 : ℕ, x₁ ≤ x0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : Shape, S.Reduced →
      (uwz c1 (top x0 (sdata S)) : ℝ) ≤ TsqU c S ∧
      ((progU c1 x0 (sdata S)).length : ℝ) ≤ TsqU c S ∧
      ∀ j, jSel x0 (sdata S) = some j →
        (generalCostG (Khat x0 j) (ehat x0 j) (Dhat x0 C j) S.totalWidth S.maxWidth S.m : ℝ) ≤
          TsqU c S := by
  set x0 := x₁ + 24 + ⌈C⌉₊ with hx0
  have hx24 : 24 ≤ x0 := by omega
  have hx1 : x₁ ≤ x0 := by omega
  have hC6 : 2 * C ≤ (2:ℝ) ^ (6 * x0) := UPLam_F_x0_bound C x₁
  refine ⟨x0, hx1, UPLam_F_c x0, UPLam_F_c_pos x0, fun S hS => ?_⟩
  unfold TsqU
  set L := S.totalWidth with hLdef
  set B := S.maxWidth with hBdef
  have hB1 : 1 ≤ B := UPLam_F_one_le_maxWidth S hS
  have hBL : B ≤ L := UPLam_F_maxWidth_le_totalWidth S hS
  have hL1 : 1 ≤ L := le_trans hB1 hBL
  have hmL : (S.m : ℝ) ≤ L := RingCSP.m_le_totalWidth hS
  -- it suffices to bound twice the work
  suffices hW : 2 * (uwz c1 (top x0 (sdata S)) : ℝ) ≤ (2 : ℝ) ^ (UPLam_F_c x0 * L / Real.sqrt (Real.logb 2 (2 + L / B))) ∧
      ∀ j, jSel x0 (sdata S) = some j →
        (generalCostG (Khat x0 j) (ehat x0 j) (Dhat x0 C j) L B S.m : ℝ) ≤ (2 : ℝ) ^ (UPLam_F_c x0 * L / Real.sqrt (Real.logb 2 (2 + L / B))) by
    refine ⟨?_, le_trans (UPLam_F_len c1 x0 (sdata S)) hW.1, hW.2⟩
    have : (0:ℝ) ≤ (uwz c1 (top x0 (sdata S)) : ℝ) := Nat.cast_nonneg _
    linarith [hW.1]
  rcases hj : jSel x0 (sdata S) with _ | j
  · -- brute force
    refine ⟨?_, fun j h => by simp at h⟩
    have hbf : top x0 (sdata S) = .bfAll (sdata S) := by simp only [top, hj]
    rw [hbf, UPLam_F_bf]
    have hlt := (jSel_eq_none x0 S hS).1 hj
    have hK0 : ((Khat x0 0 : ℕ) : ℝ) ^ 30 = (2:ℝ) ^ (30 * x0) := by
      simp only [Khat]; push_cast; rw [← pow_mul, mul_comm]
    rw [hK0] at hlt
    have h5 := UPLam_F_brute x0 (by omega) L B hB1 hBL hlt
    have hN : ((∏ x, S.dom x : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by
      rw [RingCSP.prod_dom_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (RingCSP.sum_width_le_totalWidth hS.2.2.2)
    have h2L : (1 : ℝ) ≤ (2 : ℝ) ^ L := Real.one_le_rpow (by norm_num) (by linarith)
    have h3 := RingCSP.two_mul_add_three_le L hL1
    have hsplit : (2 : ℝ) ^ (5 * L) = (2 : ℝ) ^ L * (2 : ℝ) ^ (3 * L) * (2:ℝ) ^ L := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      ring_nf
    have hN0 : (0:ℝ) ≤ ((∏ x, S.dom x : ℕ) : ℝ) := Nat.cast_nonneg _
    have hfin : 2 * ((1 + (∏ x, S.dom x) * (1 + S.m) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (5 * L) := by
      rw [hsplit]
      push_cast
      push_cast at hN hN0
      have h2L' : (2 : ℝ) ≤ (2 : ℝ) ^ L := by
        calc (2:ℝ) = 2 ^ (1:ℝ) := by norm_num
          _ ≤ 2 ^ L := Real.rpow_le_rpow_of_exponent_le (by norm_num) hL1
      have hm0 : (0:ℝ) ≤ S.m := Nat.cast_nonneg _
      have hA1 : (∏ x, (S.dom x : ℝ)) * (2 * S.m + 2) ≤ (2 : ℝ) ^ L * (2 * S.m + 2) :=
        mul_le_mul_of_nonneg_right hN (by linarith)
      have hA2 : (2 : ℝ) ^ L * (2 * S.m + 2) ≤ (2 : ℝ) ^ L * (2 * L + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hA : (∏ x, (S.dom x : ℝ)) * (2 * S.m + 2) + 2 ≤ (2 : ℝ) ^ L * (2 * L + 3) := by
        nlinarith
      have hB' : (2 : ℝ) ^ L * (2 * L + 3) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (3 * L) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have hC' : (2 : ℝ) ^ L * (2 : ℝ) ^ (3 * L) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (3 * L) * (2:ℝ) ^ L :=
        le_mul_of_one_le_right (by positivity) h2L
      nlinarith
    exact le_trans hfin (Real.rpow_le_rpow_of_exponent_le (by norm_num) h5)
  · -- the level `j`
    have hroot : top x0 (sdata S) = .root (ksU x0 j) (sdata S) := by simp only [top, hj]
    rw [hroot]
    obtain ⟨h0, hjP, hmin⟩ := jSel_eq_some x0 (by omega) S hS j hj
    have hjK : ((Khat x0 j : ℕ) : ℝ) ^ 30 ≤ L / B := by
      rcases j with _ | i
      · exact h0
      · exact hmin i (by omega)
    have hlev := UPLam_F_level C hC1 x0 hx24 hC6 L B hB1 hBL j hjK hjP
    have hW := uwz_root_le_general c1 x0 j (hseq x0 hx1 j) S hS
    have hg := general_arith_S (Khat x0 j) (UPLam_F_K_ge x0 j hx24) (ehat x0 j)
      (Dhat x0 C j) (ehat_pos x0 j) (ehat_le_one x0 j hx24)
      (Dhat_nonneg x0 C (by linarith) j) L B S.m hL1 hB1 hmL
    set K := Khat x0 j with hKdef
    have hK2 : 2 ≤ K := two_le_Khat x0 j (by omega)
    have hKR : (2:ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    set E0 := (3 * ehat x0 j + 2 / (K : ℝ) ^ 2) * L + 8 * (K : ℝ) ^ 5 * B +
        Dhat x0 C j * phi (L + 4 * B * (K : ℝ) ^ 3 + 2) with hE0
    have hE0nn : 0 ≤ E0 := by
      have := ehat_pos x0 j
      have := Dhat_nonneg x0 C (by linarith) j
      have : 0 ≤ phi (L + 4 * B * (K : ℝ) ^ 3 + 2) := phi_nonneg (by positivity)
      positivity
    have hlog0 : 0 ≤ Real.logb 2 (L + 1) := Real.logb_nonneg one_lt_two (by linarith)
    have hG : (generalCostG K (ehat x0 j) (Dhat x0 C j) L B S.m : ℝ) ≤
        (2:ℝ) ^ (E0 + 2 * Real.logb 2 (L + 1)) := by
      rw [Real.rpow_add (by norm_num)]
      have e : (L + 1) ^ 2 = (2:ℝ) ^ (2 * Real.logb 2 (L + 1)) := by
        rw [show (2:ℝ) * Real.logb 2 (L + 1) = Real.logb 2 (L + 1) * 2 by ring,
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
          Real.rpow_two]
      rw [← e]; exact hg
    have hscan : ((K ^ (K ^ 6) + 1 : ℕ) : ℝ) ≤ (2:ℝ) ^ ((K : ℝ) ^ 7 + 1) := by
      have := UPLam_F_scan K
      have h' : ((K ^ (K ^ 6) + 1 : ℕ) : ℝ) ≤ ((2 ^ (K ^ 7 + 1) : ℕ) : ℝ) := by exact_mod_cast this
      refine le_trans h' (le_of_eq ?_)
      rw [show ((K : ℝ) ^ 7 + 1) = ((K ^ 7 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      push_cast; rfl
    have hWR : (uwz c1 (.root (ksU x0 j) (sdata S)) : ℝ) ≤
        ((K ^ (K ^ 6) + 1 : ℕ) : ℝ) + (generalCostG K (ehat x0 j) (Dhat x0 C j) L B S.m : ℝ) := by
      exact_mod_cast hW
    have hsum := UPLam_F_add_rpow ((K : ℝ) ^ 7 + 1) (E0 + 2 * Real.logb 2 (L + 1))
      (by positivity) (by positivity)
    have hK7 : (3:ℝ) ≤ (K : ℝ) ^ 7 := by
      have : (2:ℝ) ^ 7 ≤ (K : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hKR 7
      linarith
    have h2 : 2 * (2:ℝ) ^ ((K : ℝ) ^ 7 + 1 + (E0 + 2 * Real.logb 2 (L + 1)) + 1) =
        (2:ℝ) ^ ((K : ℝ) ^ 7 + 1 + (E0 + 2 * Real.logb 2 (L + 1)) + 2) := by
      rw [UPLam_F_two_mul]; congr 1; ring
    have hexp : (K : ℝ) ^ 7 + 1 + (E0 + 2 * Real.logb 2 (L + 1)) + 2 ≤
        UPLam_F_c x0 * L / Real.sqrt (Real.logb 2 (2 + L / B)) := by
      rw [hE0]; linarith [hlev]
    refine ⟨?_, fun j' hj' => ?_⟩
    calc 2 * (uwz c1 (.root (ksU x0 j) (sdata S)) : ℝ)
        ≤ 2 * ((2:ℝ) ^ ((K : ℝ) ^ 7 + 1) + (2:ℝ) ^ (E0 + 2 * Real.logb 2 (L + 1))) := by
          linarith
      _ ≤ 2 * (2:ℝ) ^ ((K : ℝ) ^ 7 + 1 + (E0 + 2 * Real.logb 2 (L + 1)) + 1) := by linarith
      _ = (2:ℝ) ^ ((K : ℝ) ^ 7 + 1 + (E0 + 2 * Real.logb 2 (L + 1)) + 2) := h2
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    obtain rfl : j = j' := Option.some.inj hj'
    have hlt0 : E0 + 2 * Real.logb 2 (L + 1) ≤ (K : ℝ) ^ 7 + 1 + (E0 + 2 * Real.logb 2 (L + 1)) + 2 := by
      have : (0:ℝ) ≤ (K : ℝ) ^ 7 := by positivity
      linarith
    exact hG.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hlt0.trans hexp))

/-! ### Nodes that reach no level node -/

/-- No level node (`root`, `znf`, `ampSum`, `sigma`). -/
private def UPLam_noZ : UNode → Prop
  | .root .. => False
  | .znf .. => False
  | .ampSum .. => False
  | .sigma .. => False
  | _ => True

private theorem UPLam_noZ_oracle (ctx : UCtx) (A : ℕ) (z : List ℕ) :
    UPLam_noZ (UNode.oracleNode ctx A z) := by
  cases ctx <;> simp [UNode.oracleNode, UPLam_noZ]

private theorem UPLam_noZ_vertex (fr : UFrame) (ctx : UCtx) (v : ℕ) (w : List ℕ) :
    UPLam_noZ (UNode.vertexNode fr ctx v w) := by
  cases fr with
  | gen => simp [UNode.vertexNode, UPLam_noZ]
  | amp T s tab K pi =>
    simp only [UNode.vertexNode]
    split_ifs
    · exact UPLam_noZ_oracle _ _ _
    · simp [UPLam_noZ]
    · simp [UPLam_noZ]

private theorem UPLam_noZ_child (c1 : ℕ) (n : UNode) (hn : UPLam_noZ n) (k : ℕ) :
    UPLam_noZ ((uTree c1).child n k) := by
  show UPLam_noZ (UNode.child c1 n k)
  cases n with
  | root => exact hn.elim
  | znf => exact hn.elim
  | ampSum => exact hn.elim
  | sigma => exact hn.elim
  | bfProd y ctx =>
    cases ctx with
    | nil => simp [UNode.child, UPLam_noZ]
    | cons fr ctx => simp only [UNode.child]; exact UPLam_noZ_oracle _ _ _
  | lineProd fr ctx a w y => simp only [UNode.child]; exact UPLam_noZ_vertex _ _ _ _
  | rtSumS sd c w =>
    simp only [UNode.child]
    split_ifs <;> simp [UPLam_noZ]
  | _ => simp [UNode.child, UPLam_noZ]

private theorem UPLam_noZ_reach (c1 : ℕ) {m n : UNode} (hm : UPLam_noZ m)
    (h : (uTree c1).ReachE m n) : UPLam_noZ n := by
  induction h with
  | refl => exact hm
  | step k _ _ _ _ ih => exact UPLam_noZ_child c1 _ ih k
  | choose _ _ _ ih => exact UPLam_noZ_child c1 _ ih _

/-- A node reachable from `r` is `r` or reachable from a child of `r`. -/
private theorem UPLam_reach_child {Node O : Type} (T : UTree Node O) {r n : Node}
    (h : T.ReachE r n) : n = r ∨ ∃ k, T.ReachE (T.child r k) n := by
  induction h with
  | refl => exact Or.inl rfl
  | step k _ hnl hnc hk ih =>
    rcases ih with rfl | ⟨k', hk'⟩
    · exact Or.inr ⟨k, .refl⟩
    · exact Or.inr ⟨k', hk'.step k hnl hnc hk⟩
  | choose _ hc ha ih =>
    rcases ih with rfl | ⟨k', hk'⟩
    · exact Or.inr ⟨_, .refl⟩
    · exact Or.inr ⟨k', hk'.choose hc ha⟩

/-- Below a choose node only its `argminIdx` child is entered. -/
private theorem UPLam_reach_choose {Node O : Type} (T : UTree Node O) {r n : Node}
    (hr : T.kind r = .choose) (h : T.ReachE r n) :
    n = r ∨ T.ReachE (T.child r (T.argminIdx r)) n := by
  induction h with
  | refl => exact Or.inl rfl
  | step k _ hnl hnc hk ih =>
    rcases ih with rfl | hk'
    · exact absurd hr hnc
    · exact Or.inr (hk'.step k hnl hnc hk)
  | choose _ hc ha ih =>
    rcases ih with rfl | hk'
    · exact Or.inr .refl
    · exact Or.inr (hk'.choose hc ha)

/-- The nodes reachable from an amplified `znf` node. -/
private theorem UPLam_reach_amp (c1 : ℕ) (ks : List (ℕ × ℕ)) (fr : UFrame) (ctx : UCtx)
    (h : ampOKU ks fr = true) {n : UNode}
    (hr : (uTree c1).ReachE (.znf ks (fr :: ctx)) n) :
    n = .znf ks (fr :: ctx) ∨ n = .ampSum ks (piecesTab c1 (lamFr fr)) (fr :: ctx) ∨
    (∃ s, s < (piecesTab c1 (lamFr fr)).N ^ nRect (ks.headD (0, 0)).2 ∧
      n = .sigma ks (piecesTab c1 (lamFr fr)) s (fr :: ctx)) ∨
    ∃ s, s < (piecesTab c1 (lamFr fr)).N ^ nRect (ks.headD (0, 0)).2 ∧
      (uTree c1).ReachE ((uTree c1).child (.sigma ks (piecesTab c1 (lamFr fr)) s (fr :: ctx))
        ((uTree c1).argminIdx (.sigma ks (piecesTab c1 (lamFr fr)) s (fr :: ctx)))) n := by
  induction hr with
  | refl => exact Or.inl rfl
  | step k _ hnl hnc hk ih =>
    rcases ih with rfl | rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, hr'⟩
    · right; left; simp [uTree, UNode.child, h]
    · right; right; left; exact ⟨k, hk, rfl⟩
    · exfalso
      simp only [uTree, UNode.kind] at hnc hnl
      split_ifs at hnc with h'
      · exact hnc rfl
      · exact hnl (Or.inl (by simp [UNode.kind, h']))
    · exact Or.inr (Or.inr (Or.inr ⟨s, hs, hr'.step k hnl hnc hk⟩))
  | choose _ hc ha ih =>
    rcases ih with rfl | rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, hr'⟩
    · simp [uTree, UNode.kind] at hc
    · simp [uTree, UNode.kind] at hc
    · exact Or.inr (Or.inr (Or.inr ⟨s, hs, .refl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨s, hs, hr'.choose hc ha⟩))

/-! ### The widths on the path -/

/-- The widths of the amplified `znf` nodes on the path below a level-`j` `znf` node are bounded
by the cost bound of `ZAch`. -/
private def UPLam_ZLam (c1 x0 j : ℕ) (e D : ℝ) : Prop :=
  ∀ lam : ℕ, 1 ≤ lam → ∀ (fr : UFrame) (ctx : UCtx), fr.K = Khat x0 j →
    (∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b ∧ fr.d a b ≤ 2 ^ lam) →
    ∀ t : ℕ, (∀ A z, A < fr.K → uwz c1 (UNode.oracleNode (fr :: ctx) A z) ≤ t) →
      ∀ n, (uTree c1).ReachE (.znf (ksU x0 j).tail (fr :: ctx)) n → ∀ ks fr' ctx',
        n = .znf ks (fr' :: ctx') → ampOKU ks fr' = true →
          2 ^ lamFr fr' ≤ costS (Khat x0 j) e D lam t

private theorem UPLam_zlam_zero (c1 x0 : ℕ) (e D : ℝ) : UPLam_ZLam c1 x0 0 e D := by
  intro lam _ fr ctx _ _ t _ n hn ks fr' ctx' hn' hok
  have htail : (ksU x0 0).tail = [] := by simp [ksU]
  rw [htail] at hn
  rcases UPLam_reach_child (uTree c1) hn with h | ⟨k, hk⟩
  · rw [h] at hn'
    simp only [UNode.znf.injEq, List.cons.injEq] at hn'
    obtain ⟨rfl, rfl, -⟩ := hn'
    simp [ampOKU] at hok
  · have hc : (uTree c1).child (.znf [] (fr :: ctx)) k = .bfProd k (fr :: ctx) := by
      simp [uTree, UNode.child, ampOKU]
    rw [hc] at hk
    have := UPLam_noZ_reach c1 (by simp [UPLam_noZ]) hk
    rw [hn'] at this
    exact this.elim

/-- `2^λ ≤ costS K e D λ t` when `e K² ≥ 1` and `D ≥ 0`. -/
private theorem UPLam_pow_le_costS (K : ℕ) (e D : ℝ) (lam t : ℕ) (he : 1 ≤ e * (K : ℝ) ^ 2)
    (hD : 0 ≤ D) : 2 ^ lam ≤ costS K e D lam t := by
  unfold costS
  have hphi : 0 ≤ phi lam := phi_nonneg (Nat.cast_nonneg _)
  have hl : (0:ℝ) ≤ lam := Nat.cast_nonneg _
  have hexp : (lam : ℝ) ≤ e * (K : ℝ) ^ 2 * lam + D * phi lam := by
    nlinarith [mul_nonneg hD hphi]
  have h1 : ((2 ^ lam : ℕ) : ℝ) ≤ (2:ℝ) ^ (e * (K : ℝ) ^ 2 * lam + D * phi lam) := by
    rw [show ((2 ^ lam : ℕ) : ℝ) = (2:ℝ) ^ (lam : ℝ) by push_cast; rw [Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have h2 := Nat.le_floor h1
  nlinarith [Nat.zero_le t]

private theorem UPLam_S_foldr_le (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem UPLam_S_le_foldr (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem UPLam_S_le_maxTable (N : ℕ) (d : ℕ → ℕ → ℕ) (a b : ℕ) (ha : a < N)
    (hb : b < N) : d a b ≤ maxTable (tableOf N d) := by
  unfold maxTable tableOf
  refine le_trans ?_ (UPLam_S_le_foldr _ (((List.range N).map (d a)).foldr max 0) ?_)
  · exact UPLam_S_le_foldr _ _ (List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩)
  · simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
    exact ⟨a, ha, rfl⟩

private theorem UPLam_S_d_le (fr : UFrame) (a b : ℕ) (hab : a < b) (hb : b < fr.K) :
    fr.d a b ≤ 2 ^ lamFr fr := by
  have h := UPLam_S_le_maxTable fr.K (fun a b => if a = b then 1 else fr.d a b) a b
    (by omega) hb
  simp only [show a ≠ b by omega, ite_false] at h
  refine h.trans ((Nat.le_pow_clog (b := 2) (by norm_num) _).trans ?_)
  exact Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)

private theorem UPLam_S_ksU (x0 j : ℕ) :
    ksU x0 j = (Khat x0 j, ghat x0 j) :: (ksU x0 j).tail := by
  cases j with
  | zero => rfl
  | succ j => rw [ksU_succ]; rfl

/-- Z05f's step, for `ZAch` and the widths together. -/
private theorem UPLam_step (c1 : ℕ) (hc1 : C1OK c1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ x₁ : ℕ, ∀ x0, x₁ ≤ x0 → ∀ (j : ℕ) (e D : ℝ), 0 ≤ e → e ≤ 1 → 0 ≤ D →
      ZAch c1 x0 j e D → UPLam_ZLam c1 x0 j e D →
      ZAch c1 x0 (j + 1) ((1 / Real.sqrt 2 + 8 * zeta j) * e + 4 / (Khat x0 j : ℝ))
          (C * (ghat x0 j : ℝ) ^ 4 * (D + 1)) ∧
        UPLam_ZLam c1 x0 (j + 1) ((1 / Real.sqrt 2 + 8 * zeta j) * e + 4 / (Khat x0 j : ℝ))
          (C * (ghat x0 j : ℝ) ^ 4 * (D + 1)) := by
  obtain ⟨c₀, DP, hTab⟩ := tab_props c1 hc1
  obtain ⟨C, hC, hAr⟩ := ampU_arith c₀ DP
  refine ⟨C, hC, max 24 c₀, ?_⟩
  intro x0 hx j e D he0 he1 hD hA hL
  have hx24 : 24 ≤ x0 := le_trans (le_max_left _ _) hx
  have hxc : c₀ ≤ x0 := le_trans (le_max_right _ _) hx
  have key : ∀ lam : ℕ, 1 ≤ lam → ∀ (fr : UFrame) (ctx : UCtx), fr.K = Khat x0 (j + 1) →
      (∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b ∧ fr.d a b ≤ 2 ^ lam) →
      ∀ t : ℕ, (∀ A z, A < fr.K → uwz c1 (UNode.oracleNode (fr :: ctx) A z) ≤ t) →
      uwz c1 (.znf (ksU x0 (j + 1)).tail (fr :: ctx)) ≤
          costS (Khat x0 (j + 1)) ((1 / Real.sqrt 2 + 8 * zeta j) * e + 4 / (Khat x0 j : ℝ))
            (C * (ghat x0 j : ℝ) ^ 4 * (D + 1)) lam t ∧
        ∀ n, (uTree c1).ReachE (.znf (ksU x0 (j + 1)).tail (fr :: ctx)) n → ∀ ks fr' ctx',
          n = .znf ks (fr' :: ctx') → ampOKU ks fr' = true →
          2 ^ lamFr fr' ≤ costS (Khat x0 (j + 1))
            ((1 / Real.sqrt 2 + 8 * zeta j) * e + 4 / (Khat x0 j : ℝ))
            (C * (ghat x0 j : ℝ) ^ 4 * (D + 1)) lam t := by
    intro lam hlam fr ctx hK hd t ht
    rw [ksU_succ]
    simp only [List.tail_cons]
    set K' := Khat x0 j with hK'def
    set g := ghat x0 j with hgdef
    have hK'2 : 2 ≤ K' := two_le_Khat x0 j (by omega)
    have hKg : K' ≤ g := Khat_le_ghat x0 j
    have hg2 : 2 ≤ g := le_trans hK'2 hKg
    have hfrK : fr.K = g * g := by rw [hK, Khat_succ]
    have hpos : ∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b := fun a b h1 h2 => (hd a b h1 h2).1
    have hok : ampOKU (ksU x0 j) fr = true := ampOKU_ksU x0 j (by omega) fr hK hpos
    set lam₀ := lamFr fr with hlam₀
    have hlam₀1 : 1 ≤ lam₀ := one_le_lamFr fr
    have hlam₀le : lam₀ ≤ lam := lamFr_le fr lam hlam fun a b h1 h2 => (hd a b h1 h2).2
    set tab := piecesTab c1 lam₀ with htabdef
    obtain ⟨htl, hp⟩ := hTab lam₀ hlam₀1
    have hp' : PiecesProps c₀ DP tab.lam tab.N tab.Af tab.crf tab.ccf tab.frf tab.hrf tab.fcf
        tab.hcf := by rw [htl]; exact hp
    have htl1 : 1 ≤ tab.lam := by rw [htl]; exact hlam₀1
    have hle : ∀ a b, a < b → b < fr.K → fr.d a b ≤ 2 ^ tab.lam := by
      intro a b h1 h2; rw [htl]; exact UPLam_S_d_le fr a b h1 h2
    have hhead : (ksU x0 j).headD (0, 0) = (K', g) := by
      rw [UPLam_S_ksU]; rfl
    set ks' := (ksU x0 j).tail with hks'
    have hks : ksU x0 j = (K', g) :: ks' := UPLam_S_ksU x0 j
    have ht' : ∀ A z, A < g * g → uwz c1 (UNode.oracleNode (fr :: ctx) A z) ≤ t := by
      intro A z hA'; exact ht A z (by rw [hfrK]; exact hA')
    set tc := costS K' e D (lamC (Wamp g tab.lam DP) (Pamp g tab.lam) g K' (zeta j))
      (tC (Wamp g tab.lam DP) (Pamp g tab.lam) g K' (zeta j) ((t + 2) * lineT g tab.lam c₀))
      with htc
    have hcl := fun s => ampU_class c1 fr g K' ks' tab s hg2 hfrK htl1 hpos hle hp' hK'2 hKg
      (zeta j) (zeta_pos j) (le_trans (zeta_le j) (by norm_num)) (G2_ghat x0 j hx24) ctx t ht'
    have hsig : ∀ s < tab.N ^ nRect ((ksU x0 j).headD (0, 0)).2,
        uwz c1 (UNode.sigma (ksU x0 j) tab s (fr :: ctx)) ≤ K' ^ g + 1 + tc := by
      intro s _
      obtain ⟨k₀, hk₀, hcl⟩ := hcl s
      rw [hks]
      refine uwz_sigma_le c1 K' g ks' tab s fr ctx (by omega) k₀ hk₀ tc ?_
      intro k hk hsc
      obtain ⟨hdk, htk⟩ := hcl k hk hsc
      have hKk : (ampFrame ((K', g) :: ks') tab s fr k).K = K' := rfl
      exact hA _ (le_max_left _ _) (ampFrame ((K', g) :: ks') tab s fr k) (fr :: ctx) hKk
        (fun A B h1 h2 => hdk A B h1 (by rw [hKk] at h2; exact h2)) _
        (fun A z h => htk A z (by rw [hKk] at h; exact h))
    have harith := hAr K' g tab.lam lam tab.N e D (zeta j) hK'2 hKg htl1 he0 he1 hD (zeta_pos j)
      (zeta_le j) (G1_ghat x0 j hx24) (G3_ghat x0 j c₀ hxc) hp'.n_le (by rw [htl]; exact hlam₀le) t
    rw [Khat_succ]
    refine ⟨?_, ?_⟩
    · have hmain := uwz_znf_amp_le c1 (ksU x0 j) fr ctx hok _ hsig
      rw [hhead] at hmain
      refine hmain.trans ?_
      simpa only [add_assoc] using harith
    · intro n hn ks fr' ctx' hn' hok'
      rcases UPLam_reach_amp c1 (ksU x0 j) fr ctx hok hn with rfl | rfl | ⟨s, -, rfl⟩ | ⟨s, hs, hr⟩
      · simp only [UNode.znf.injEq, List.cons.injEq] at hn'
        obtain ⟨-, hfr, -⟩ := hn'
        rw [← hfr]
        refine le_trans (Nat.pow_le_pow_right (by norm_num) hlam₀le) ?_
        apply UPLam_pow_le_costS
        · have hz := zeta_pos j
          have hKR : (2:ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'2
          have hgR : (K' : ℝ) ≤ (g : ℝ) := by exact_mod_cast hKg
          have hX : (K' : ℝ) ≤ ((g * g : ℕ) : ℝ) ^ 2 := by
            push_cast
            have hgg : (g : ℝ) ≤ g * g := by nlinarith
            have hgg2 : (g : ℝ) * g ≤ (g * g) ^ 2 := by nlinarith
            linarith
          have h4 : (4:ℝ) ≤ 4 / (K' : ℝ) * ((g * g : ℕ) : ℝ) ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
          have h1 : 0 ≤ (1 / Real.sqrt 2 + 8 * zeta j) * e * ((g * g : ℕ) : ℝ) ^ 2 := by
            positivity
          rw [add_mul]; linarith
        · have : (0:ℝ) ≤ (g : ℝ) ^ 4 := by positivity
          have : (0:ℝ) ≤ D + 1 := by linarith
          positivity
      · cases hn'
      · cases hn'
      · obtain ⟨k₀, hk₀, hcl'⟩ := hcl s
        rw [hks] at hr
        have hKpos : 0 < K' ^ g := pow_pos (by omega) _
        have hlt := (uTree c1).argminIdx_lt (.sigma ((K', g) :: ks') tab s (fr :: ctx)) hKpos
        have hle := (uTree c1).argminIdx_le (.sigma ((K', g) :: ks') tab s (fr :: ctx)) k₀ hk₀
        obtain ⟨hdk, htk⟩ := hcl' _ hlt hle
        have hKk : (ampFrame ((K', g) :: ks') tab s fr
            ((uTree c1).argminIdx (.sigma ((K', g) :: ks') tab s (fr :: ctx)))).K = K' := rfl
        have hb := hL _ (le_max_left _ _) _ (fr :: ctx) hKk
          (fun A B h1 h2 => hdk A B h1 (by rw [hKk] at h2; exact h2)) _
          (fun A z h => htk A z (by rw [hKk] at h; exact h)) n hr ks fr' ctx' hn' hok'
        rw [hhead] at hs
        have hN1 : 1 ≤ tab.N ^ nRect g := by
          have hs' : s < tab.N ^ nRect g := hs
          omega
        calc 2 ^ lamFr fr' ≤ tc := hb
          _ ≤ tab.N ^ nRect g * (K' ^ g + 1 + tc) := by nlinarith
          _ ≤ 2 + tab.N ^ nRect g * (K' ^ g + 1 + tc) := by omega
          _ ≤ _ := by simpa only [add_assoc] using harith
  exact ⟨fun lam hlam fr ctx hK hd t ht => (key lam hlam fr ctx hK hd t ht).1,
    fun lam hlam fr ctx hK hd t ht => (key lam hlam fr ctx hK hd t ht).2⟩

/-- Z05's induction, for `ZAch` and the widths together. -/
private theorem UPLam_seq (c1 : ℕ) (hc1 : C1OK c1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ x₁ : ℕ, ∀ x0, x₁ ≤ x0 → ∀ j,
      ZAch c1 x0 j (ehat x0 j) (Dhat x0 C j) ∧ UPLam_ZLam c1 x0 j (ehat x0 j) (Dhat x0 C j) := by
  obtain ⟨C, hC1, x₁, hstep⟩ := UPLam_step c1 hc1
  refine ⟨C, hC1, max x₁ 24, ?_⟩
  intro x0 hx j
  have hx1 : x₁ ≤ x0 := le_trans (le_max_left _ _) hx
  have hx24 : 24 ≤ x0 := le_trans (le_max_right _ _) hx
  have hC0 : 0 ≤ C := by linarith
  induction j with
  | zero => exact ⟨zach_zero c1 x0, UPLam_zlam_zero c1 x0 _ _⟩
  | succ j ih =>
    exact hstep x0 hx1 j _ _ (ehat_pos x0 j).le (ehat_le_one x0 j hx24)
      (Dhat_nonneg x0 C hC0 j) ih.1 ih.2

/-- **P14.** The work, the length and the widths on the path, for one `x0` and `c`. -/
theorem lam_path (c1 : ℕ) (hc1 : C1OK c1) : ∃ x0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ S : Shape, S.Reduced →
    (uwz c1 (top x0 (sdata S)) : ℝ) ≤ TsqU c S ∧
    ((progU c1 x0 (sdata S)).length : ℝ) ≤ TsqU c S ∧
    ∀ n, (uTree c1).ReachE (top x0 (sdata S)) n → ∀ ks fr ctx, n = .znf ks (fr :: ctx) →
      ampOKU ks fr = true → (2 : ℝ) ^ lamFr fr ≤ TsqU c S := by
  obtain ⟨C, hC1, x₁, hseq⟩ := UPLam_seq c1 hc1
  obtain ⟨x0, hx0, c, hc, hfin⟩ := UPLam_final c1 C hC1 x₁ fun x0 h j => (hseq x0 h j).1
  refine ⟨x0, c, hc, fun S hS => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hfin S hS
  refine ⟨h1, h2, ?_⟩
  intro n hn ks fr ctx hn' hok
  rcases hj : jSel x0 (sdata S) with _ | j
  · have htop : top x0 (sdata S) = .bfAll (sdata S) := by simp only [top, hj]
    rw [htop] at hn
    have := UPLam_noZ_reach c1 (by simp [UPLam_noZ]) hn
    rw [hn'] at this
    exact this.elim
  · have htop : top x0 (sdata S) = .root (ksU x0 j) (sdata S) := by simp only [top, hj]
    rw [htop] at hn
    obtain ⟨lam, t, hlam, hcost, k₀, hk₀, hgood⟩ := UPLam_root c1 x0 j S hS
    have hhd : (ksU x0 j).headD (0, 0) = (Khat x0 j, ghat x0 j) := by
      rw [UPLam_G_ksU]; rfl
    have hK1 : 1 ≤ Khat x0 j := UPLam_G_Khat_pos x0 j
    have hkind : (uTree c1).kind (.root (ksU x0 j) (sdata S)) = .choose := by
      rw [UPLam_G_ksU]
      simp [uTree, UNode.kind, rootOKU, hK1]
    have har : (uTree c1).arity (.root (ksU x0 j) (sdata S)) =
        Khat x0 j ^ (Khat x0 j ^ 6) := by
      show ((ksU x0 j).headD (0, 0)).1 ^ (((ksU x0 j).headD (0, 0)).1 ^ 6) = _
      rw [hhd]
    rcases UPLam_reach_choose (uTree c1) hkind hn with h | hr
    · rw [h] at hn'; cases hn'
    · have hk₀' : k₀ < (uTree c1).arity (.root (ksU x0 j) (sdata S)) := har ▸ hk₀
      have hlt := (uTree c1).argminIdx_lt (.root (ksU x0 j) (sdata S))
        (by rw [har]; exact pow_pos (by omega) _)
      have hle := (uTree c1).argminIdx_le (.root (ksU x0 j) (sdata S)) k₀ hk₀'
      set kst := (uTree c1).argminIdx (.root (ksU x0 j) (sdata S)) with hkst
      have hle' : (genFrameU (sdata S) (Khat x0 j) kst).score ≤
          (genFrameU (sdata S) (Khat x0 j) k₀).score := by
        have e1 : ∀ k, (uTree c1).score (.root (ksU x0 j) (sdata S)) k =
            (genFrameU (sdata S) (Khat x0 j) k).score := by
          intro k
          show (genFrameU (sdata S) ((ksU x0 j).headD (0, 0)).1 k).score = _
          rw [hhd]
        rw [e1, e1] at hle
        exact hle
      obtain ⟨hd, ht⟩ := hgood kst (har ▸ hlt) hle'
      have hch : (uTree c1).child (.root (ksU x0 j) (sdata S)) kst =
          .znf (ksU x0 j).tail [genFrameU (sdata S) (Khat x0 j) kst] := by
        show UNode.znf (ksU x0 j).tail [genFrameU (sdata S) ((ksU x0 j).headD (0, 0)).1 kst] = _
        rw [hhd]
      rw [hch] at hr
      have hb := (hseq x0 hx0 j).2 lam hlam (genFrameU (sdata S) (Khat x0 j) kst) [] rfl hd t ht
        n hr ks fr ctx hn' hok
      rw [hcost] at hb
      have hbR : ((2 ^ lamFr fr : ℕ) : ℝ) ≤
          (generalCostG (Khat x0 j) (ehat x0 j) (Dhat x0 C j) S.totalWidth S.maxWidth S.m : ℝ) := by
        exact_mod_cast hb
      push_cast at hbR
      exact hbR.trans (h3 j hj)

end RingCSP.Unif
