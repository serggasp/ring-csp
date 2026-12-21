module

public import RingCSP.Alg.SizeRoot
public import RingCSP.Alg.RateChoice

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front

private theorem SizeRate_pow_aux (t m : ℕ) (hm : 59 ≤ m) (h : t ≤ 2 ^ m + 1 + 2 ^ 58) :
    t ≤ 2 ^ (2 * m) := by
  have hX : 2 ^ 59 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h2 : 2 ^ m * 2 ≤ 2 ^ (2 * m) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 1 + 2 ^ 58 ≤ 2 ^ 59 := by norm_num
  omega
private theorem SizeRate_nil_arith (t : ℕ) (h : t ≤ 256 ^ (256 ^ 6) + 1 + 2 ^ 58) :
    t ≤ 2 ^ (2 ^ 52) := by
  have e0 : ∀ n : ℕ, (256 : ℕ) ^ n = 2 ^ (8 * n) := fun n => by rw [pow_mul]; norm_num
  have e2 : (8 : ℕ) * 256 ^ 6 = 2 ^ 51 := by norm_num
  have e3 : (2 : ℕ) ^ 52 = 2 * 2 ^ 51 := by norm_num
  rw [e0, e2] at h
  rw [e3]
  exact SizeRate_pow_aux t _ (by norm_num) h

private theorem SizeRate_genFrame_g (G : RCNF) (K k : ℕ) : (genFrame G K k).g = K ^ 6 := by
  simp [Frame.g, Frame.pi, genFrame, listOf]

private theorem SizeRate_root_aux (K : ℕ) (hK : 1 ≤ K) (t : ℕ)
    (h : ∀ k, tsz (Node.znf [] [genFrame [] K k]) ≤ t) :
    tsz (Node.root [K] []) ≤ K ^ (K ^ 6) + 1 + t :=
  tsz_root_le K [] [] hK 0 (pow_pos (by omega) _) t (fun k _ _ => h k)

/-- `log₂ y ≤ 3√y` for `y ≥ 1` (as in `RateArith`). -/
private lemma SizeRate_logb_le_sqrt {y : ℝ} (hy : 1 ≤ y) : Real.logb 2 y ≤ 3 * Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 (by linarith)
  have hlog : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hs
  have h2 := Real.log_two_gt_d9
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith [mul_pos hs (show (0:ℝ) < Real.log 2 - 2 / 3 by linarith)]

/-- `log₂(L+1) · log₂(2+L) ≤ 9(L+2)` for `L ≥ 1` (as in `RateArith`). -/
private lemma SizeRate_logb_prod_le {L : ℝ} (hL : 1 ≤ L) :
    Real.logb 2 (L + 1) * Real.logb 2 (2 + L) ≤ 9 * (L + 2) := by
  have hb0 : 0 ≤ Real.logb 2 (2 + L) := Real.logb_nonneg one_lt_two (by linarith)
  have ha := SizeRate_logb_le_sqrt (show (1:ℝ) ≤ L + 1 by linarith)
  have hb := SizeRate_logb_le_sqrt (show (1:ℝ) ≤ 2 + L by linarith)
  have hs2 : Real.sqrt (L + 1) ^ 2 = L + 1 := Real.sq_sqrt (by linarith)
  have ht2 : Real.sqrt (2 + L) ^ 2 = 2 + L := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ 3 * Real.sqrt (L + 1) := by positivity
  have hm := mul_le_mul ha hb hb0 hs0
  nlinarith [sq_nonneg (Real.sqrt (L + 1) - Real.sqrt (2 + L))]

/-- The exponent at the level `jOf L B`, times `Λ^{1/61}`, is `≤ 2^58 L`. -/
private theorem SizeRate_core (L B : ℕ) (hB : 1 ≤ B) (hBL : B ≤ L) :
    ((Kseq (jOf L B) : ℝ) ^ 7 + ((3 * eseq (jOf L B) + 2 / (Kseq (jOf L B) : ℝ) ^ 2) * (L : ℝ) +
        8 * (Kseq (jOf L B) : ℝ) ^ 5 * (B : ℝ)) + 2 * Real.logb 2 ((L : ℝ) + 1) + 1) *
      (Real.logb 2 (2 + (L : ℝ) / (B : ℝ))) ^ ((1 : ℝ) / 61) ≤ (2 : ℝ) ^ 58 * (L : ℝ) := by
  have hq1 : 1 ≤ L / B := (Nat.one_le_div_iff (by omega)).2 hBL
  have hqB : L / B * B ≤ L := Nat.div_mul_le_self L B
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast (hB.trans hBL)
  have hBr : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hBLr : (B:ℝ) ≤ L := by exact_mod_cast hBL
  have hqBr : ((L / B : ℕ) : ℝ) * B ≤ L := by exact_mod_cast hqB
  obtain ⟨_, hhi⟩ := natLog_div_le_logb L B (by omega) hq1
  set N := Nat.log 2 (L / B) with hN
  set ℓ : ℝ := (L : ℝ) / B with hℓ
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ, le_div_iff₀ (by linarith)]; linarith
  have hℓL : ℓ ≤ L := div_le_self (by linarith) hBr
  set Λ := Real.logb 2 (2 + ℓ) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]
    linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛn : Λ ≤ Real.logb 2 ℓ + 2 := by
    rw [hΛ, Real.logb_le_iff_le_rpow one_lt_two (by linarith), Real.rpow_add (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_two]
    nlinarith
  have hΛN : Λ < (N : ℝ) + 3 := by linarith
  have hΛL : Λ ≤ Real.logb 2 (2 + L) := by
    rw [hΛ]
    exact (Real.logb_le_logb one_lt_two (by linarith) (by linarith)).2 (by linarith)
  set R := Λ ^ ((1:ℝ) / 61) with hR
  have hR0 : 0 ≤ R := by rw [hR]; exact Real.rpow_nonneg hΛ0 _
  have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_rpow hΛ1 (by norm_num)
  have hRΛ : R ≤ Λ := by
    rw [hR]
    calc Λ ^ ((1:ℝ) / 61) ≤ Λ ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hΛ1 (by norm_num)
      _ = Λ := Real.rpow_one Λ
  have hR61 : R ^ 61 = Λ := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hΛ0]
    norm_num
  -- the logarithmic term
  have h_d : 2 * Real.logb 2 ((L : ℝ) + 1) * R ≤ 54 * L := by
    have hlogL : 0 ≤ Real.logb 2 ((L : ℝ) + 1) := Real.logb_nonneg one_lt_two (by linarith)
    have hd1 : Real.logb 2 ((L : ℝ) + 1) * R ≤
        Real.logb 2 ((L : ℝ) + 1) * Real.logb 2 (2 + L) :=
      mul_le_mul_of_nonneg_left (hRΛ.trans hΛL) hlogL
    have hd2 := SizeRate_logb_prod_le hLr
    linarith
  by_cases hcase : N < 128
  · have hj0 : jOf L B = 0 := jOf_zero_of_lt L B hcase
    rw [hj0]
    have hK0 : ((Kseq 0 : ℕ) : ℝ) = 256 := by norm_num [Kseq]
    have he0 : eseq 0 = 1 / 2 := by simp [eseq]
    rw [hK0, he0]
    have hN128 : (N : ℝ) ≤ 127 := by exact_mod_cast (show N ≤ 127 by omega)
    have hR2 : R ≤ 2 := by
      by_contra hcon
      push Not at hcon
      have h2 : (2:ℝ) ^ 61 ≤ R ^ 61 := pow_le_pow_left₀ (by norm_num) hcon.le 61
      linarith
    have hLR : (L : ℝ) * R ≤ L * 2 := mul_le_mul_of_nonneg_left hR2 (by linarith)
    have hBR' : (B : ℝ) * R ≤ L * R := mul_le_mul_of_nonneg_right hBLr hR0
    have e : ((256:ℝ) ^ 7 + ((3 * (1 / 2) + 2 / 256 ^ 2) * (L : ℝ) + 8 * 256 ^ 5 * (B : ℝ)) +
        2 * Real.logb 2 ((L : ℝ) + 1) + 1) * R = 256 ^ 7 * R + (3 * (1 / 2) + 2 / 256 ^ 2) *
        (L * R) + 8 * 256 ^ 5 * (B * R) + 2 * Real.logb 2 ((L : ℝ) + 1) * R + R := by ring
    rw [e]
    linarith
  · push Not at hcase
    obtain ⟨hs1, hs2⟩ := jOf_spec L B hcase
    set j := jOf L B with hj
    have h128q : 2 ^ 128 ≤ L / B :=
      (Nat.pow_le_pow_right (by norm_num) hcase).trans (Nat.pow_log_le_self 2 (by omega))
    have hKq : Kseq j ^ 16 ≤ L / B := by
      have := Kseq_jOf_pow_le L B
      rwa [max_eq_right h128q] at this
    set K : ℝ := ((Kseq j : ℕ) : ℝ) with hKdef
    have hK16 : K ^ 16 ≤ ((L / B : ℕ) : ℝ) := by rw [hKdef]; exact_mod_cast hKq
    have hKnat256 : 256 ≤ Kseq j :=
      le_trans (Nat.le_self_pow (Nat.succ_ne_zero j) 256) (Kseq_ge j)
    have hK256 : (256:ℝ) ≤ K := by rw [hKdef]; exact_mod_cast hKnat256
    have hKnat : 8 * 12 ^ j ≤ Kseq j := by rw [Kseq_eq]; exact Nat.lt_two_pow_self.le
    have hK8 : 8 * (12:ℝ) ^ j ≤ K := by rw [hKdef]; exact_mod_cast hKnat
    have hNX : (N : ℝ) < 1536 * (12:ℝ) ^ j := by
      have : N < 1536 * 12 ^ j := by rw [pow_succ] at hs2; omega
      exact_mod_cast this
    have hN128 : (128 : ℝ) ≤ N := by exact_mod_cast hcase
    have hΛ2N : Λ ≤ 2 * N := by linarith
    -- `R ≤ K`
    have hRK : R ≤ K := by
      by_contra hcon
      push Not at hcon
      have h1 : K ^ 61 < R ^ 61 := pow_lt_pow_left₀ hcon (by linarith) (by norm_num)
      have h2 : (256:ℝ) ^ 60 ≤ K ^ 60 := pow_le_pow_left₀ (by norm_num) hK256 60
      have h3 : K ^ 61 = K * K ^ 60 := by ring
      have h4 : 8 * (12:ℝ) ^ j * 256 ^ 60 ≤ K * K ^ 60 :=
        mul_le_mul hK8 h2 (by positivity) (by linarith)
      have hX : (0:ℝ) ≤ (12:ℝ) ^ j := by positivity
      have h5 : (12:ℝ) ^ j * 3072 ≤ (12:ℝ) ^ j * (8 * 256 ^ 60) :=
        mul_le_mul_of_nonneg_left (by norm_num) hX
      have e5 : 8 * (12:ℝ) ^ j * 256 ^ 60 = (12:ℝ) ^ j * (8 * 256 ^ 60) := by ring
      linarith
    -- `R ≤ 2 N^{1/61}`
    have hx0 : (0:ℝ) ≤ (N : ℝ) ^ ((1:ℝ) / 61) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hx61 : ((N : ℝ) ^ ((1:ℝ) / 61)) ^ 61 = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hR2N : R ≤ 2 * (N : ℝ) ^ ((1:ℝ) / 61) := by
      apply le_of_pow_le_pow_left₀ (by norm_num : (61:ℕ) ≠ 0) (by positivity)
      rw [mul_pow, hx61, hR61]
      have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
      linarith
    have he := eseq_jOf_le L B
    have he0 : 0 ≤ eseq j := (eseq_pos j).le
    have heR : eseq j * R ≤ 1.2 := by
      have h1 := mul_le_mul_of_nonneg_left hR2N he0
      have e : eseq j * (2 * (N : ℝ) ^ ((1:ℝ) / 61)) =
          2 * (eseq j * (N : ℝ) ^ ((1:ℝ) / 61)) := by ring
      have he' : eseq j * (N : ℝ) ^ ((1:ℝ) / 61) ≤ 0.6 := he
      linarith
    have h2K : 2 / K ^ 2 * R ≤ 1 := by
      have hK2 : (0:ℝ) < K ^ 2 := pow_pos (by linarith) 2
      rw [div_mul_eq_mul_div, div_le_one hK2]
      have h2K' : 2 * K ≤ K * K := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have e2 : K ^ 2 = K * K := by ring
      linarith
    have hfirst : (3 * eseq j + 2 / K ^ 2) * L * R ≤ 4.6 * L := by
      have h1 : (3 * eseq j + 2 / K ^ 2) * R ≤ 4.6 := by
        have e : (3 * eseq j + 2 / K ^ 2) * R = 3 * (eseq j * R) + 2 / K ^ 2 * R := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ L by linarith)
      have e : (3 * eseq j + 2 / K ^ 2) * L * R = (3 * eseq j + 2 / K ^ 2) * R * L := by ring
      linarith
    have hK1 : (1:ℝ) ≤ K := by linarith
    have hK8le : K ^ 8 ≤ K ^ 16 := pow_le_pow_right₀ hK1 (by norm_num)
    have hK6le : K ^ 6 ≤ K ^ 16 := pow_le_pow_right₀ hK1 (by norm_num)
    have hqL : ((L / B : ℕ) : ℝ) ≤ L := by
      have := le_mul_of_one_le_right (Nat.cast_nonneg (L / B) : (0:ℝ) ≤ ((L / B : ℕ) : ℝ)) hBr
      linarith
    have hK7R : K ^ 7 * R ≤ L := by
      have : K ^ 7 * R ≤ K ^ 7 * K := mul_le_mul_of_nonneg_left hRK (by positivity)
      have e : K ^ 7 * K = K ^ 8 := by ring
      linarith
    have hK5R : 8 * K ^ 5 * B * R ≤ 8 * L := by
      have h1 : K ^ 5 * R ≤ K ^ 5 * K := mul_le_mul_of_nonneg_left hRK (by positivity)
      have e : K ^ 5 * K = K ^ 6 := by ring
      have h2 : K ^ 5 * R ≤ ((L / B : ℕ) : ℝ) := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ B by linarith)
      have e3 : 8 * K ^ 5 * B * R = 8 * (K ^ 5 * R * B) := by ring
      linarith
    have hK7 : (1:ℝ) ≤ K ^ 7 := one_le_pow₀ hK1
    have hRL : R ≤ L := by
      have : R ≤ K ^ 7 * R := le_mul_of_one_le_left hR0 hK7
      linarith
    have e : ((K : ℝ) ^ 7 + ((3 * eseq j + 2 / K ^ 2) * (L : ℝ) + 8 * K ^ 5 * (B : ℝ)) +
        2 * Real.logb 2 ((L : ℝ) + 1) + 1) * R = K ^ 7 * R + (3 * eseq j + 2 / K ^ 2) * L * R +
        8 * K ^ 5 * B * R + 2 * Real.logb 2 ((L : ℝ) + 1) * R + R := by ring
    rw [e]
    have h69 : (69:ℝ) * L ≤ 2 ^ 58 * L := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
    linarith

/-- **The rate.** -/
theorem tsz_leafRoot_rate : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (G : RCNF), G.WF n → G.Covers n →
    (∀ cl ∈ G, cl ≠ []) → G ≠ [] →
    (tsz (leafRoot G) : ℝ) ≤ (2 : ℝ) ^ (c * (totalLen G.scopes : ℝ) /
      (Real.logb 2 (2 + (totalLen G.scopes : ℝ) / (maxLen G.scopes : ℝ))) ^ ((1 : ℝ) / 61)) := by
  refine ⟨(2 : ℝ) ^ 58, by positivity, fun n G hwf hcov hne hm => ?_⟩
  have hL := one_le_totalLen G hne hm
  have hB := one_le_maxLen G hne hm
  have hBL := maxLen_le_totalLen G
  have h := tsz_rootJ_explicit n G hwf hcov hne hm (jOf (totalLen G.scopes) (maxLen G.scopes))
  have hleaf : leafRoot G = rootJ G (jOf (totalLen G.scopes) (maxLen G.scopes)) := rfl
  rw [hleaf]
  have hcore := SizeRate_core _ _ hB hBL
  have hscan := scan_le (jOf (totalLen G.scopes) (maxLen G.scopes))
  generalize totalLen G.scopes = L at *
  generalize maxLen G.scopes = B at *
  generalize jOf L B = j at *
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hBr : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hBLr : (B:ℝ) ≤ L := by exact_mod_cast hBL
  have hs : ((Kseq j : ℕ) : ℝ) ^ (Kseq j ^ 6) + 1 ≤ (2:ℝ) ^ (((Kseq j : ℕ) : ℝ) ^ 7) := by
    have h' : ((Kseq j ^ (Kseq j ^ 6) + 1 : ℕ) : ℝ) ≤ ((2 ^ (Kseq j ^ 7) : ℕ) : ℝ) := by
      exact_mod_cast hscan
    push_cast at h'
    rw [show ((Kseq j : ℕ) : ℝ) ^ 7 = ((Kseq j ^ 7 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    exact h'
  have hsq : ((L : ℝ) + 1) ^ 2 = (2:ℝ) ^ (2 * Real.logb 2 ((L : ℝ) + 1)) := by
    rw [show (2:ℝ) * Real.logb 2 ((L : ℝ) + 1) = Real.logb 2 ((L : ℝ) + 1) * 2 by ring,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
      Real.rpow_two]
  rw [hsq, ← Real.rpow_add (by norm_num)] at h
  have hX0 : 0 ≤ (3 * eseq j + 2 / ((Kseq j : ℕ) : ℝ) ^ 2) * (L : ℝ) +
      8 * ((Kseq j : ℕ) : ℝ) ^ 5 * (B : ℝ) := by
    have := eseq_pos j; positivity
  have hlog0 : 0 ≤ Real.logb 2 ((L : ℝ) + 1) := Real.logb_nonneg one_lt_two (by linarith)
  generalize hb : (3 * eseq j + 2 / ((Kseq j : ℕ) : ℝ) ^ 2) * (L : ℝ) +
      8 * ((Kseq j : ℕ) : ℝ) ^ 5 * (B : ℝ) = X at h hX0 hcore
  have hK7 : (0:ℝ) ≤ ((Kseq j : ℕ) : ℝ) ^ 7 := by positivity
  generalize ((Kseq j : ℕ) : ℝ) = K at h hs hcore hK7
  have hΛ1 : 1 ≤ Real.logb 2 (2 + (L : ℝ) / (B : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
    have : 0 ≤ (L : ℝ) / B := by positivity
    linarith
  have hR1 : 1 ≤ (Real.logb 2 (2 + (L : ℝ) / (B : ℝ))) ^ ((1 : ℝ) / 61) :=
    Real.one_le_rpow hΛ1 (by norm_num)
  generalize (Real.logb 2 (2 + (L : ℝ) / (B : ℝ))) ^ ((1 : ℝ) / 61) = R at hcore hR1 ⊢
  generalize Real.logb 2 ((L : ℝ) + 1) = lg at h hcore hlog0
  have ha1 : (1:ℝ) ≤ (2:ℝ) ^ (K ^ 7) := Real.one_le_rpow (by norm_num) hK7
  have hb1 : (1:ℝ) ≤ (2:ℝ) ^ (X + 2 * lg) := Real.one_le_rpow (by norm_num) (by linarith)
  have h2 : (2:ℝ) ^ (K ^ 7) + (2:ℝ) ^ (X + 2 * lg) ≤ (2:ℝ) ^ (K ^ 7 + (X + 2 * lg) + 1) := by
    rw [Real.rpow_add (by norm_num) (K ^ 7 + (X + 2 * lg)) 1,
      Real.rpow_add (by norm_num) (K ^ 7) (X + 2 * lg), Real.rpow_one]
    nlinarith
  have h3 : K ^ 7 + (X + 2 * lg) + 1 ≤ (2:ℝ) ^ 58 * (L : ℝ) / R := by
    rw [le_div_iff₀ (by linarith)]
    have e : (K ^ 7 + (X + 2 * lg) + 1) * R = (K ^ 7 + X + 2 * lg + 1) * R := by ring
    linarith
  have h4 := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) h3
  linarith

/-- **The rate for clauses of width `≤ k`.** -/
theorem tsz_leafRoot_rate_k : ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ) (G : RCNF), 1 ≤ k →
    (∀ cl ∈ G, cl.length ≤ k) → G.WF n → G.Covers n → (∀ cl ∈ G, cl ≠ []) → G ≠ [] →
    (tsz (leafRoot G) : ℝ) ≤ (2 : ℝ) ^ (c * (totalLen G.scopes : ℝ) /
      (Real.logb 2 (2 + (totalLen G.scopes : ℝ) / (k : ℝ))) ^ ((1 : ℝ) / 61)) := by
  obtain ⟨c, hc, hrate⟩ := tsz_leafRoot_rate
  refine ⟨c, hc, fun k n G hk hkw hwf hcov hne hm => ?_⟩
  refine (hrate n G hwf hcov hne hm).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hL := one_le_totalLen G hne hm
  have hB := one_le_maxLen G hne hm
  have hBk := maxLen_le G k hkw
  generalize totalLen G.scopes = L at *
  generalize maxLen G.scopes = B at *
  have hLr : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have hBr : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hBkr : (B:ℝ) ≤ k := by exact_mod_cast hBk
  have hdiv : (L:ℝ) / k ≤ (L:ℝ) / B := div_le_div_of_nonneg_left hLr (by linarith) hBkr
  have hΛ1 : 1 ≤ Real.logb 2 (2 + (L : ℝ) / (k : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
    have : 0 ≤ (L : ℝ) / k := by positivity
    linarith
  have hΛ : Real.logb 2 (2 + (L : ℝ) / (k : ℝ)) ≤ Real.logb 2 (2 + (L : ℝ) / (B : ℝ)) :=
    (Real.logb_le_logb one_lt_two (by positivity) (by positivity)).2 (by linarith)
  have hR : (Real.logb 2 (2 + (L : ℝ) / (k : ℝ))) ^ ((1 : ℝ) / 61) ≤
      (Real.logb 2 (2 + (L : ℝ) / (B : ℝ))) ^ ((1 : ℝ) / 61) :=
    Real.rpow_le_rpow (by linarith) hΛ (by norm_num)
  have hRpos : 0 < (Real.logb 2 (2 + (L : ℝ) / (k : ℝ))) ^ ((1 : ℝ) / 61) :=
    Real.rpow_pos_of_pos (by linarith) _
  exact div_le_div_of_nonneg_left (by positivity) hRpos hR

/-- The empty formula. -/
theorem tsz_leafRoot_nil : tsz (leafRoot []) ≤ 2 ^ (2 ^ 52) := by
  have hj : jOf (totalLen (RCNF.scopes [])) (maxLen (RCNF.scopes [])) = 0 :=
    jOf_zero_of_lt _ _ (by simp [RCNF.scopes, totalLen, maxLen])
  have hroot : leafRoot [] = Node.root [256] [] := by
    unfold leafRoot rootJ; rw [hj, ksOf_zero]; rfl
  rw [hroot]
  have hbN : ∀ k, (genFrame [] 256 k).bN = 0 := by
    intro k; simp [Frame.bN, genFrame, RCNF.scopes]
  have hlineD : ∀ k a b, (genFrame [] 256 k).lineD a b = 1 := by
    intro k a b
    simp only [Frame.lineD, Frame.baseShape, shapeCG, CG.cdProd, hbN]
    simp [edgesOver, pairs]
  have hd : ∀ k a b, (genFrame [] 256 k).d a b = 1 := by
    intro k a b
    simp only [Frame.d, Frame.lineShape, shapeCG, CG.cdProd]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
    exact hlineD k _ _
  have hshape : ∀ k, (genFrame [] 256 k).shape.cdProd (fun _ => 0) 0 0 = 1 := by
    intro k
    simp only [Frame.shape, shapeCG, CG.cdProd]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
    exact hd k _ _
  have hg : ∀ k, (genFrame [] 256 k).g = 256 ^ 6 := by
    intro k
    exact SizeRate_genFrame_g [] 256 k
  have hK : ∀ k, (genFrame [] 256 k).K = 256 := by
    intro k; simp [Frame.K, genFrame]
  have hline : ∀ k a w, tsz (Node.lineSum (genFrame [] 256 k) [] a w) ≤ 2 := by
    intro k a w
    have h := tsz_lineSum_le (genFrame [] 256 k) [] a w 0 (fun v w' hv => by
      simp [members, hbN] at hv)
    rw [hlineD] at h
    simpa using h
  have hclass : ∀ k A z, tsz (Node.classSum (genFrame [] 256 k) [] A z) ≤ 2 + 2 ^ 49 := by
    intro k A z
    have h := tsz_classSum_le (genFrame [] 256 k) [] A z 2 (fun a w _ => hline k a w)
    rw [hd] at h
    have hm : (members (genFrame [] 256 k).g (genFrame [] 256 k).piF A).length ≤ 256 ^ 6 := by
      unfold members
      exact (List.length_filter_le _ _).trans (by rw [List.length_range, hg])
    have e : (2 : ℕ) ^ 49 = 2 * 256 ^ 6 := by norm_num
    rw [e]
    generalize (256 : ℕ) ^ 6 = X at hm ⊢
    generalize (members (genFrame [] 256 k).g (genFrame [] 256 k).piF A).length = M at hm h
    nlinarith
  have hznf : ∀ k, tsz (Node.znf [] [genFrame [] 256 k]) ≤ 2 ^ 58 := by
    intro k
    have h := tsz_znf_brute_le [] (genFrame [] 256 k) [] rfl (2 + 2 ^ 49) (fun A z _ => by
      show tsz (Node.classSum (genFrame [] 256 k) [] A z) ≤ 2 + 2 ^ 49
      exact hclass k A z)
    rw [hshape, hK] at h
    have e : (2 : ℕ) ^ 58 = 512 * 2 ^ 49 := by norm_num
    rw [e]
    have hX : 4 ≤ (2 : ℕ) ^ 49 := by norm_num
    generalize (2 : ℕ) ^ 49 = X at h hX ⊢
    omega
  exact SizeRate_nil_arith _ (SizeRate_root_aux 256 (by norm_num) _ hznf)

end RingCSP.Alg
