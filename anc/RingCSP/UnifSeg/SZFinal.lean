module

public import RingCSP.UnifSeg.SZGen
public import RingCSP.UnifSeg.SZStep
public import RingCSP.UnifSeg.SZAmpOK
public import RingCSP.Unif.UZFinal
public import RingCSP.Unif.UPDefs

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

private theorem SZFinal_bf (c1 cp : ℕ) (S : Shape) :
    uwzS c1 cp (.bfAll (sdata S)) = 1 + (∏ x, S.dom x) * (1 + S.m) := by
  simp [uwzS, UTree.uwork, uTreeS, SNode.height, SNode.kind, SNode.arity, SNode.child, sdata,
    List.prod_ofFn]

/-- The exponent constant. -/
private noncomputable def SZFinal_c (x0 : ℕ) : ℝ :=
  30000 + 105 * (3 * (x0:ℝ) + 6) + 5 * (30 * (x0:ℝ) + 1)

private lemma SZFinal_c_pos (x0 : ℕ) : 0 < SZFinal_c x0 := by
  unfold SZFinal_c; positivity

/-- `log₂ y ≤ 6 w` when `0 < y ≤ w⁴` and `w > 0`. -/
private lemma SZFinal_logb_le {y w : ℝ} (hy : 0 < y) (hw : 0 < w) (h : y ≤ w ^ 4) :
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

/-- Brute force: `5 L ≤ c L / √log₂(2 + L/B)` when `L/B < 2^{30 x0}`. -/
private lemma SZFinal_brute (x0 : ℕ) (hx : 1 ≤ x0) (L B : ℝ) (hB : 1 ≤ B) (hBL : B ≤ L)
    (hcase : L / B < (2:ℝ) ^ (30 * x0)) :
    5 * L ≤ SZFinal_c x0 * L / Real.sqrt (Real.logb 2 (2 + L / B)) := by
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
  have hc : 5 * (30 * (x0:ℝ) + 1) ≤ SZFinal_c x0 := by
    unfold SZFinal_c; have : (0:ℝ) ≤ x0 := Nat.cast_nonneg _; linarith
  nlinarith [mul_le_mul_of_nonneg_left hS30 hL0, mul_le_mul_of_nonneg_left hc hL0]

/-- The level `j` (a copy of `sqrt_choice`'s second case for the given `j`, with the scan term
`2 K̂_j^7` added). -/
private lemma SZFinal_level (c₀ : ℕ) (C : ℝ) (hC : 1 ≤ C) (x0 : ℕ) (hx : 24 ≤ x0) (hx1 : x1S c₀ ≤ x0)
    (hC6 : 2 * C ≤ 2 ^ (6 * x0)) (L B : ℝ) (hB : 1 ≤ B) (hBL : B ≤ L) (j : ℕ)
    (hjK : ((Khat x0 j : ℕ) : ℝ) ^ 30 ≤ L / B)
    (hjP : L / B < ((Khat x0 (j + 1) : ℕ) : ℝ) ^ 30) :
    (3 * ehatS c₀ x0 j + 2 / (Khat x0 j : ℝ) ^ 2) * L + 8 * (Khat x0 j : ℝ) ^ 5 * B +
        Dhat x0 C j * phi (L + 4 * B * (Khat x0 j : ℝ) ^ 3 + 2) + 2 * Real.logb 2 (L + 1) +
        2 * (Khat x0 j : ℝ) ^ 7 ≤
      SZFinal_c x0 * L / Real.sqrt (Real.logb 2 (2 + L / B)) := by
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
    push Not at h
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
      (SZFinal_logb_le hLpos htpos (by rw [ht4]))
  have hS7t : S ≤ 7 * t := by linarith
  have hlogL1 : Real.logb 2 (L + 1) ≤ 12 * t := by
    have := SZFinal_logb_le (y := L + 1) (w := 2 * t) (by linarith) (by linarith) (by
      rw [show (2 * t) ^ 4 = 16 * t ^ 4 by ring, ht4]; linarith)
    linarith
  have hlog7 : Real.logb 2 (7 * L + 2) ≤ 12 * t := by
    have := SZFinal_logb_le (y := 7 * L + 2) (w := 2 * t) (by linarith) (by linarith) (by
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
  have hE1 : ehatS c₀ x0 j * S ≤ 35 * (3 * (x0:ℝ) + 6) := by
    have hkey1 : ehatS c₀ x0 j ^ 2 * (kk x0 j : ℝ) ≤ (3 * (x0:ℝ) + 6) * 4 := by
      have hb := ehatS_sq c₀ x0 j hx1
      have he0 : 0 ≤ ehatS c₀ x0 j ^ 2 := sq_nonneg _
      have h1 : ehatS c₀ x0 j ^ 2 * (kk x0 j : ℝ) ≤ ehatS c₀ x0 j ^ 2 * ((3 * (x0:ℝ) + 6) * 2 ^ j) :=
        mul_le_mul_of_nonneg_left hkUp he0
      calc ehatS c₀ x0 j ^ 2 * (kk x0 j : ℝ) ≤ ehatS c₀ x0 j ^ 2 * ((3 * (x0:ℝ) + 6) * 2 ^ j) := h1
        _ = (3 * (x0:ℝ) + 6) * (ehatS c₀ x0 j ^ 2 * 2 ^ j) := by ring
        _ ≤ (3 * (x0:ℝ) + 6) * 4 :=
          mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 3 * (x0:ℝ) + 6 by linarith)
    have hsq' : (ehatS c₀ x0 j * S) ^ 2 ≤ 1204 * (3 * (x0:ℝ) + 6) := by
      calc (ehatS c₀ x0 j * S) ^ 2 = ehatS c₀ x0 j ^ 2 * Λ := by rw [mul_pow, hS2]
        _ ≤ ehatS c₀ x0 j ^ 2 * (301 * (kk x0 j : ℝ)) := mul_le_mul_of_nonneg_left hΛk (sq_nonneg _)
        _ = 301 * (ehatS c₀ x0 j ^ 2 * (kk x0 j : ℝ)) := by ring
        _ ≤ 301 * ((3 * (x0:ℝ) + 6) * 4) := by linarith [hkey1]
        _ = 1204 * (3 * (x0:ℝ) + 6) := by ring
    have hM0 : (0:ℝ) ≤ 35 * (3 * (x0:ℝ) + 6) := by linarith
    have hM : 1204 * (3 * (x0:ℝ) + 6) ≤ (35 * (3 * (x0:ℝ) + 6)) ^ 2 := by
      have hq : (1:ℝ) ≤ 3 * (x0:ℝ) + 6 := by linarith
      have e : (35 * (3 * (x0:ℝ) + 6)) ^ 2 = 1225 * (3 * (x0:ℝ) + 6) * (3 * (x0:ℝ) + 6) := by ring
      rw [e]
      linarith [mul_le_mul_of_nonneg_left hq (show (0:ℝ) ≤ 1225 * (3 * (x0:ℝ) + 6) by linarith)]
    have hX0 : 0 ≤ ehatS c₀ x0 j * S := mul_nonneg (ehatS_pos c₀ x0 j).le hS0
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
  have hE1' : 3 * ehatS c₀ x0 j * L * S ≤ 105 * (3 * (x0:ℝ) + 6) * L := by
    linarith [mul_le_mul_of_nonneg_left hE1 hL0]
  have hE2' : 2 / K ^ 2 * L * S ≤ 602 * L := by
    linarith [mul_le_mul_of_nonneg_left hE2 hL0]
  have hE3' : 8 * K ^ 5 * B * S ≤ 2408 * L := by linarith [hE3]
  rw [le_div_iff₀ hSpos]
  have hc : (105 * (3 * (x0:ℝ) + 6) + 15000) * L ≤ SZFinal_c x0 * L := by
    unfold SZFinal_c
    exact mul_le_mul_of_nonneg_right (by linarith) hL0
  linarith [hE1', hE2', hE3', hE4, hE5, hE6, hc]

private lemma SZFinal_one_le_maxWidth (S : Shape) (hS : S.Reduced) : 1 ≤ S.maxWidth := by
  have hc0 : 1 ≤ S.cwidth ⟨0, hS.1⟩ := by
    obtain ⟨x, hx⟩ := hS.2.1 ⟨0, hS.1⟩
    exact (RingCSP.one_le_width (hS.2.2.1 x)).trans
      (Finset.single_le_sum (fun y _ => RingCSP.width_nonneg y) hx)
  have hbdd : BddAbove (Set.range S.cwidth) := (Set.finite_range _).bddAbove
  unfold Shape.maxWidth
  exact hc0.trans (le_ciSup hbdd _)

private lemma SZFinal_maxWidth_le_totalWidth (S : Shape) (hS : S.Reduced) :
    S.maxWidth ≤ S.totalWidth := by
  have : Nonempty (Fin S.m) := ⟨⟨0, hS.1⟩⟩
  unfold Shape.maxWidth
  apply ciSup_le
  intro c
  exact Finset.single_le_sum (fun d _ => Finset.sum_nonneg (fun y _ => RingCSP.width_nonneg y))
    (Finset.mem_univ c)

private lemma SZFinal_K_ge (x0 j : ℕ) (hx : 24 ≤ x0) : 256 ≤ Khat x0 j := by
  rw [Khat_eq]
  have h1 : x0 * 2 ^ j ≤ kk x0 j := kk_lower x0 j
  have h2 : 24 ≤ x0 * 2 ^ j := le_trans hx (Nat.le_mul_of_pos_right _ (by positivity))
  calc 256 = 2 ^ 8 := by norm_num
    _ ≤ 2 ^ kk x0 j := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma SZFinal_x0_bound (C : ℝ) (c₀ : ℕ) :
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
private lemma SZFinal_scan (K : ℕ) : K ^ (K ^ 6) + 1 ≤ 2 ^ (K ^ 7 + 1) := by
  have h1 : K ^ (K ^ 6) ≤ 2 ^ (K ^ 7) := by
    calc K ^ (K ^ 6) ≤ (2 ^ K) ^ (K ^ 6) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (K ^ 7) := by rw [← pow_mul]; ring_nf
  have h2 : 1 ≤ 2 ^ (K ^ 7) := Nat.one_le_two_pow
  have h3 : 2 ^ (K ^ 7 + 1) = 2 * 2 ^ (K ^ 7) := by ring
  omega

private lemma SZFinal_two_mul (A : ℝ) : 2 * (2:ℝ) ^ A = (2:ℝ) ^ (A + 1) := by
  rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring

/-- `2^a + 2^b ≤ 2^{a+b+1}` for `a, b ≥ 0`. -/
private lemma SZFinal_add_rpow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2:ℝ) ^ a + (2:ℝ) ^ b ≤ (2:ℝ) ^ (a + b + 1) := by
  have h1 : (2:ℝ) ^ a ≤ (2:ℝ) ^ (a + b) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2:ℝ) ^ b ≤ (2:ℝ) ^ (a + b) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_add (by norm_num), Real.rpow_one]
  linarith

/-- **Z09.** One `x0` (independent of `cp`) and one exponent `c`. -/
theorem uwzS_top_le (c1 : ℕ) (hc1 : C1OK c1) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ (cp : ℕ) (S : Shape), S.Reduced →
      (uwzS c1 cp (topS x0 cp (sdata S)) : ℝ) ≤ TsqU c S := by
  obtain ⟨c₀, C, hC1, hseq⟩ := zachS_seq c1 hc1
  set x0 := x1S c₀ + 24 + ⌈C⌉₊ with hx0
  have hx24 : 24 ≤ x0 := by omega
  have hx1 : x1S c₀ ≤ x0 := by omega
  have hC6 : 2 * C ≤ (2:ℝ) ^ (6 * x0) := SZFinal_x0_bound C (x1S c₀)
  refine ⟨x0, by omega, SZFinal_c x0, SZFinal_c_pos x0, fun cp S hS => ?_⟩
  unfold TsqU
  set L := S.totalWidth with hLdef
  set B := S.maxWidth with hBdef
  have hB1 : 1 ≤ B := SZFinal_one_le_maxWidth S hS
  have hBL : B ≤ L := SZFinal_maxWidth_le_totalWidth S hS
  have hL1 : 1 ≤ L := le_trans hB1 hBL
  have hmL : (S.m : ℝ) ≤ L := RingCSP.m_le_totalWidth hS
  suffices hW : 2 * (uwzS c1 cp (topS x0 cp (sdata S)) : ℝ) ≤
      (2 : ℝ) ^ (SZFinal_c x0 * L / Real.sqrt (Real.logb 2 (2 + L / B))) by
    have : (0:ℝ) ≤ (uwzS c1 cp (topS x0 cp (sdata S)) : ℝ) := Nat.cast_nonneg _
    linarith
  rcases hj : jSel x0 (sdata S) with _ | j
  · -- brute force
    have hbf : topS x0 cp (sdata S) = .bfAll (sdata S) := by simp only [topS, hj]
    rw [hbf, SZFinal_bf]
    have hlt := (jSel_eq_none x0 S hS).1 hj
    have hK0 : ((Khat x0 0 : ℕ) : ℝ) ^ 30 = (2:ℝ) ^ (30 * x0) := by
      simp only [Khat]; push_cast; rw [← pow_mul, mul_comm]
    rw [hK0] at hlt
    have h5 := SZFinal_brute x0 (by omega) L B hB1 hBL hlt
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
    have hroot : topS x0 cp (sdata S) = .root (ksS x0 j) (padTop x0 cp j) (sdata S) := by
      simp only [topS, hj]
    rw [hroot]
    obtain ⟨h0, hjP, hmin⟩ := jSel_eq_some x0 (by omega) S hS j hj
    have hjK : ((Khat x0 j : ℕ) : ℝ) ^ 30 ≤ L / B := by
      rcases j with _ | i
      · exact h0
      · exact hmin i (by omega)
    have hlev := SZFinal_level c₀ C hC1 x0 hx24 hx1 hC6 L B hB1 hBL j hjK hjP
    have hW := uwzS_root_le_general c1 cp x0 j (hseq cp x0 hx1 j) (padTop x0 cp j)
      (padOK_padTop cp x0 j) S hS
    have hg := general_arith_S (Khat x0 j) (SZFinal_K_ge x0 j hx24) (ehatS c₀ x0 j)
      (Dhat x0 C j) (ehatS_pos c₀ x0 j) (ehatS_le_one c₀ x0 j hx1)
      (Dhat_nonneg x0 C (by linarith) j) L B S.m hL1 hB1 hmL
    set K := Khat x0 j with hKdef
    have hK2 : 2 ≤ K := two_le_Khat x0 j (by omega)
    have hKR : (2:ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    set E0 := (3 * ehatS c₀ x0 j + 2 / (K : ℝ) ^ 2) * L + 8 * (K : ℝ) ^ 5 * B +
        Dhat x0 C j * phi (L + 4 * B * (K : ℝ) ^ 3 + 2) with hE0
    have hE0nn : 0 ≤ E0 := by
      have := ehatS_pos c₀ x0 j
      have := Dhat_nonneg x0 C (by linarith) j
      have : 0 ≤ phi (L + 4 * B * (K : ℝ) ^ 3 + 2) := phi_nonneg (by positivity)
      positivity
    have hlog0 : 0 ≤ Real.logb 2 (L + 1) := Real.logb_nonneg one_lt_two (by linarith)
    have hG : (generalCostG K (ehatS c₀ x0 j) (Dhat x0 C j) L B S.m : ℝ) ≤
        (2:ℝ) ^ (E0 + 2 * Real.logb 2 (L + 1)) := by
      rw [Real.rpow_add (by norm_num)]
      have e : (L + 1) ^ 2 = (2:ℝ) ^ (2 * Real.logb 2 (L + 1)) := by
        rw [show (2:ℝ) * Real.logb 2 (L + 1) = Real.logb 2 (L + 1) * 2 by ring,
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
          Real.rpow_two]
      rw [← e]; exact hg
    have hscan : ((K ^ (K ^ 6) + 1 : ℕ) : ℝ) ≤ (2:ℝ) ^ ((K : ℝ) ^ 7 + 1) := by
      have := SZFinal_scan K
      have h' : ((K ^ (K ^ 6) + 1 : ℕ) : ℝ) ≤ ((2 ^ (K ^ 7 + 1) : ℕ) : ℝ) := by exact_mod_cast this
      refine le_trans h' (le_of_eq ?_)
      rw [show ((K : ℝ) ^ 7 + 1) = ((K ^ 7 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      push_cast; rfl
    have hWR : (uwzS c1 cp (.root (ksS x0 j) (padTop x0 cp j) (sdata S)) : ℝ) ≤
        ((K ^ (K ^ 6) + 1 : ℕ) : ℝ) + (generalCostG K (ehatS c₀ x0 j) (Dhat x0 C j) L B S.m : ℝ) := by
      exact_mod_cast hW
    have hsum := SZFinal_add_rpow ((K : ℝ) ^ 7 + 1) (E0 + 2 * Real.logb 2 (L + 1))
      (by positivity) (by positivity)
    have hK7 : (3:ℝ) ≤ (K : ℝ) ^ 7 := by
      have : (2:ℝ) ^ 7 ≤ (K : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hKR 7
      linarith
    have h2 : 2 * (2:ℝ) ^ ((K : ℝ) ^ 7 + 1 + (E0 + 2 * Real.logb 2 (L + 1)) + 1) =
        (2:ℝ) ^ ((K : ℝ) ^ 7 + 1 + (E0 + 2 * Real.logb 2 (L + 1)) + 2) := by
      rw [SZFinal_two_mul]; congr 1; ring
    have hexp : (K : ℝ) ^ 7 + 1 + (E0 + 2 * Real.logb 2 (L + 1)) + 2 ≤
        SZFinal_c x0 * L / Real.sqrt (Real.logb 2 (2 + L / B)) := by
      rw [hE0]; linarith [hlev]
    calc 2 * (uwzS c1 cp (.root (ksS x0 j) (padTop x0 cp j) (sdata S)) : ℝ)
        ≤ 2 * ((2:ℝ) ^ ((K : ℝ) ^ 7 + 1) + (2:ℝ) ^ (E0 + 2 * Real.logb 2 (L + 1))) := by
          linarith
      _ ≤ 2 * (2:ℝ) ^ ((K : ℝ) ^ 7 + 1 + (E0 + 2 * Real.logb 2 (L + 1)) + 1) := by linarith
      _ = (2:ℝ) ^ ((K : ℝ) ^ 7 + 1 + (E0 + 2 * Real.logb 2 (L + 1)) + 2) := h2
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

end RingCSP.UnifSeg
