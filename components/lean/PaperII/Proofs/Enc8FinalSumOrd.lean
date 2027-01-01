/-
Paper II, Appendix A, Part G, `enc:final-sum` (support): part (iv), the orders of the numbers
`E_G`, `K_G`, `q_max` and `w_ν^G`.
-/
import PaperII.Proofs.Enc8FinalSumParts
import PaperII.Proofs.Enc8Blocks

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PaperII.Batch8.G.Enc8Final

open PaperII.Batch8.G Finset

/-- The arithmetic of part (iv), with the numbers as real variables. -/
lemma orders_arith (N L μ ct A Hb Mt lN h ks H' Rtr Q' nrw Y q lgt Hpf Mpf Rpf EG KG : ℝ)
    (hN : 0 ≤ N) (hL : 1 ≤ L) (hμ : 0 ≤ μ) (hct : 0 ≤ ct) (hA : 0 ≤ A) (hLi : L ≤ N * L + 1)
    (hHb : Hb ≤ A * ((N + 1) * L) + 16 * N) (hMt : Mt ≤ A * (N + 1)) (hMt0 : 0 ≤ Mt)
    (hlN : lN ≤ A + L) (hlN0 : 0 ≤ lN) (hh : h ≤ 2 * L) (hh0 : 0 ≤ h) (hks : ks ≤ N + 1)
    (eH : H' = Hb + μ) (eR : Rtr = 2 * (H' + 4 * Mt + 4)) (eQ : Q' = Rtr + Mt * lN)
    (hnrw : nrw ≤ 3 * (Hb + 2)) (eY : Y = H' + nrw + Q') (hq : q ≤ ks + Y) (hq0 : 0 ≤ q)
    (hlgt : lgt ≤ Y * (3 * L + 6))
    (ePf : Hpf = H' + 2 * Rtr + Mt * (lN + 3) + 2 * Y + lgt + q * (ct * L + 1))
    (eM : Mpf = 20 * (h + 1) * q) (eRp : Rpf = 2 * (Hpf + 4 * Mpf + 4))
    (eE : EG = Q' + Rpf + q * ct * L)
    (eK : KG = Hpf + 2 * Rtr + Mt * (2 * lN + 1) + 3 * Rpf + 2 * q * ct * L + Mpf) :
    EG ≤ 2 ^ 20 * (A + 1) ^ 2 * (ct + 1) * (N * L ^ 2 + L * μ + 1) ∧
    KG ≤ 2 ^ 20 * (A + 1) ^ 2 * (ct + 1) * (N * L ^ 2 + L * μ + 1) ∧
    q ≤ 2 ^ 20 * (A + 1) ^ 2 * (N * L + μ + 1) := by
  set Z := (A + 1) ^ 2 with hZ
  set S := N * L + μ + 1 with hS
  set T := N * L ^ 2 + L * μ + 1 with hT
  have hZ1 : 1 ≤ Z := by simp only [Z]; nlinarith only [hA]
  have hAZ : A ≤ Z := by simp only [Z]; nlinarith only [hA]
  have hL0 : 0 ≤ L := by linarith
  have hNL : N ≤ N * L := by nlinarith only [hN, hL]
  have hNL2 : N * L ≤ N * L ^ 2 := by
    have := mul_nonneg (mul_nonneg hN hL0) (by linarith : 0 ≤ L - 1)
    have e : N * L ^ 2 - N * L = N * L * (L - 1) := by ring
    linarith
  have hLμ : μ ≤ L * μ := by nlinarith only [hμ, hL]
  have hS1 : 1 ≤ S := by linarith
  have f1 : N + 1 ≤ S := by linarith
  have f2 : (N + 1) * L ≤ 2 * S := by
    have e : (N + 1) * L = N * L + L := by ring
    linarith
  have f3 : S ≤ T := by linarith
  have f4 : S * L ≤ 2 * T := by
    have e : S * L = N * L ^ 2 + L * μ + L := by simp only [S]; ring
    linarith
  set W := Z * S with hW
  have hSW : S ≤ W := le_mul_of_one_le_left (by linarith) hZ1
  have hW1 : 1 ≤ W := by linarith
  have hHbW : Hb ≤ 18 * W := by
    have h1 : A * ((N + 1) * L) ≤ Z * (2 * S) := mul_le_mul hAZ f2 (by positivity) (by linarith)
    have e : Z * (2 * S) = 2 * W := by simp only [W]; ring
    linarith
  have hMtW : Mt ≤ W := by
    have : A * (N + 1) ≤ Z * S := mul_le_mul hAZ f1 (by positivity) (by linarith)
    linarith
  have hlN' : lN ≤ (A + 1) * L := by
    have : A ≤ A * L := by nlinarith only [hA, hL]
    have e : (A + 1) * L = A * L + L := by ring
    linarith
  have hMlW : Mt * lN ≤ 2 * W := by
    have h1 : Mt * lN ≤ (A * (N + 1)) * ((A + 1) * L) :=
      mul_le_mul hMt hlN' hlN0 (by positivity)
    have hAA : A * (A + 1) ≤ Z := by simp only [Z]; nlinarith only [hA]
    have h2 : (A * (N + 1)) * ((A + 1) * L) ≤ Z * (2 * S) := by
      calc (A * (N + 1)) * ((A + 1) * L) = (A * (A + 1)) * ((N + 1) * L) := by ring
        _ ≤ Z * (2 * S) := mul_le_mul hAA f2 (by positivity) (by linarith)
    have e : Z * (2 * S) = 2 * W := by simp only [W]; ring
    linarith
  have hμW : μ ≤ W := by linarith
  have hksW : ks ≤ W := by linarith
  have hH' : H' ≤ 19 * W := by linarith
  have hR : Rtr ≤ 54 * W := by linarith
  have hQ : Q' ≤ 56 * W := by linarith
  have hnr : nrw ≤ 60 * W := by linarith
  have hY : Y ≤ 175 * W := by linarith
  have hqW : q ≤ 176 * W := by linarith
  set WL := W * L with hWL
  have hWLT : WL ≤ 2 * Z * T := by
    have h1 : Z * (S * L) ≤ Z * (2 * T) := mul_le_mul_of_nonneg_left f4 (by linarith)
    have e1 : WL = Z * (S * L) := by simp only [WL, W]; ring
    have e2 : Z * (2 * T) = 2 * Z * T := by ring
    linarith
  have hWT : W ≤ Z * T := mul_le_mul_of_nonneg_left f3 (by linarith)
  have hlg : lgt ≤ 525 * WL + 1050 * W := by
    have h1 : Y * (3 * L + 6) ≤ (175 * W) * (3 * L + 6) :=
      mul_le_mul_of_nonneg_right hY (by linarith)
    have e : (175 * W) * (3 * L + 6) = 525 * WL + 1050 * W := by simp only [WL]; ring
    linarith
  have hMt3 : Mt * (lN + 3) ≤ 5 * W := by
    have e : Mt * (lN + 3) = Mt * lN + 3 * Mt := by ring
    linarith
  have hqc : q * (ct * L) ≤ 176 * (ct * WL) := by
    have h1 : q * (ct * L) ≤ (176 * W) * (ct * L) :=
      mul_le_mul_of_nonneg_right hqW (by positivity)
    have e : (176 * W) * (ct * L) = 176 * (ct * WL) := by simp only [WL]; ring
    linarith
  have hPf : Hpf ≤ 1800 * W + 525 * WL + 176 * (ct * WL) := by
    have e : q * (ct * L + 1) = q * (ct * L) + q := by ring
    rw [ePf, e]; linarith
  have hMp : Mpf ≤ 7040 * WL + 3520 * W := by
    have h1 : (h + 1) * q ≤ (2 * L + 1) * (176 * W) := mul_le_mul (by linarith) hqW hq0 (by linarith)
    have e1 : 20 * (h + 1) * q = 20 * ((h + 1) * q) := by ring
    have e2 : (2 * L + 1) * (176 * W) = 352 * WL + 176 * W := by simp only [WL]; ring
    rw [eM, e1]; linarith
  have hRp : Rpf ≤ 2 * (1800 * W + 525 * WL + 176 * (ct * WL) + 4 * (7040 * WL + 3520 * W) + 4) := by
    rw [eRp]; linarith
  have hqcL : q * ct * L ≤ 176 * (ct * WL) := by
    have : q * ct * L = q * (ct * L) := by ring
    linarith
  have hctWL0 : 0 ≤ ct * WL := by positivity
  have hWL0 : 0 ≤ WL := by positivity
  have hEG : EG ≤ 2 ^ 18 * W + 2 ^ 18 * WL + 2 ^ 12 * (ct * WL) := by
    rw [eE]; linarith
  have hMt2 : Mt * (2 * lN + 1) ≤ 5 * W := by
    have e : Mt * (2 * lN + 1) = 2 * (Mt * lN) + Mt := by ring
    linarith
  have hKG : KG ≤ 2 ^ 18 * W + 2 ^ 18 * WL + 2 ^ 12 * (ct * WL) := by
    have h1 : 2 * q * ct * L ≤ 352 * (ct * WL) := by
      have : 2 * q * ct * L = 2 * (q * (ct * L)) := by ring
      linarith
    rw [eK]; linarith
  have hctWL : ct * WL ≤ ct * (2 * Z * T) := mul_le_mul_of_nonneg_left hWLT hct
  have hfin : ∀ E : ℝ, E ≤ 2 ^ 18 * W + 2 ^ 18 * WL + 2 ^ 12 * (ct * WL) →
      E ≤ 2 ^ 20 * Z * (ct + 1) * T := by
    intro E hE
    have hZT : 0 ≤ Z * T := by positivity
    have e : 2 ^ 20 * Z * (ct + 1) * T = 2 ^ 20 * (Z * T) + 2 ^ 20 * (ct * (Z * T)) := by ring
    have e2 : ct * (2 * Z * T) = 2 * (ct * (Z * T)) := by ring
    have e3 : 2 * Z * T = 2 * (Z * T) := by ring
    have hc0 : 0 ≤ ct * (Z * T) := by positivity
    rw [e]; linarith
  refine ⟨hfin _ hEG, hfin _ hKG, ?_⟩
  have hW0 : 0 ≤ W := by linarith
  have e : 2 ^ 20 * Z * S = 2 ^ 20 * W := by simp only [W]; ring
  linarith

/-! ### The numbers of an instance -/

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

lemma ell0 : ell 0 = 1 := by
  unfold ell; rw [Nat.clog_of_two_le (by norm_num) (by norm_num)]; simp

lemma lam0 : lam 0 = 1 := by
  unfold lam; rw [ell0]; rw [Nat.clog_of_two_le (by norm_num) (by norm_num)]; simp

lemma hStd1 : hStd 1 = 0 := by decide

lemma lam_pos (N : ℕ) : 1 ≤ lam N := by
  unfold lam
  have : 1 ≤ ell N := by
    unfold ell; exact Nat.clog_pos (by norm_num) (by omega)
  exact Nat.clog_pos (by norm_num) (by omega)

/-- `H_rec`, `M_tr` and `w_ν^G` are of the orders `N λ`, `N`, `ℓ`. -/
lemma basic_A (B C : ℕ) (hC : 1 ≤ C) : ∃ A : ℕ, ∀ x : RedInput, x.Hyp B C →
    Hrec (keyData x C) (params x) ≤ A * ((x.Ngen + 1) * lam x.Ngen) ∧
    Mtr (keyData x C) (params x) ≤ A * (x.Ngen + 1) ∧
    wNu (keyData x C) (params x) ≤ A * ell x.Ngen := by
  set β : ℕ := (max B 2) ^ 2
  have hβ : 4 ≤ β := Nat.pow_le_pow_left (le_max_right B 2) 2
  obtain ⟨c1, hc1, hnum⟩ := Enc8Numbers.numbers_core (3 * β + C + 2 : ℝ)
  refine ⟨⌈c1⌉₊ + 2 * C + 10, ?_⟩
  intro x hx
  set N := x.Ngen with hNdef
  have hn : (keyData x C).n = 2 * x.I0.n0 + 1 := rfl
  have hNn : x.I0.n0 ≤ N := by simp [N, RedInput.Ngen]
  have hNr : x.I0.r ≤ N := by simp [N, RedInput.Ngen]
  have hNsum : N = x.I0.n0 + x.I0.r := rfl
  have hnc : (NF.I1 x).further.length ≤ x.I0.r + 2 * x.I0.n0 := Batch7.Proofs.nc_le x
  have hk : x.U.card ≤ x.I0.n0 := Batch7.Proofs.k_le x
  have hr' : (keyData x C).r' ≤ ((NF.I1 x).further.length) * β + x.U.card := by
    have := Batch7.Proofs.r'_le x hx
    have e : (keyData x C).r' = Batch7.PF.r' x := List.length_map _
    rw [e]; exact this
  have hr'N : (keyData x C).r' ≤ 3 * β * N := by
    have h1 : (NF.I1 x).further.length * β ≤ 2 * N * β := Nat.mul_le_mul_right _ (by omega)
    have h2 : x.U.card ≤ N * β := (hk.trans hNn).trans (Nat.le_mul_of_pos_right _ (by omega))
    have e : 3 * β * N = 2 * N * β + N * β := by ring
    omega
  have hD : (keyData x C).D ≤ (C + 2) * ell N := Batch7.Proofs.D_le x hC
  have hc1A : c1 ≤ (⌈c1⌉₊ : ℝ) := Nat.le_ceil _
  by_cases hN : 1 ≤ N
  · have hNn' : (x.I0.n0 : ℝ) ≤ N := by exact_mod_cast hNn
    have hnR : ((keyData x C).n : ℝ) ≤ 2 * N + 1 := by rw [hn]; push_cast; linarith
    have hr'R : ((keyData x C).r' : ℝ) ≤ (3 * β + C + 2 : ℝ) * N := by
      have : ((keyData x C).r' : ℝ) ≤ 3 * β * N := by exact_mod_cast hr'N
      have : (0 : ℝ) ≤ (C + 2) * N := by positivity
      nlinarith
    have hDR : ((keyData x C).D : ℝ) ≤ (3 * β + C + 2 : ℝ) * ell N := by
      have : ((keyData x C).D : ℝ) ≤ (C + 2) * ell N := by exact_mod_cast hD
      have : (0 : ℝ) ≤ 3 * β * ell N := by positivity
      nlinarith
    have H := hnum (keyData x C) N hN hnR hr'R hDR
    have hH := H.2.2.2.2.2.2.2.2.2.2
    have hM := H.2.2.2.2.1
    have hW := H.2.2.2.2.2.2.2.1
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hL0 : (0 : ℝ) ≤ lam N := by positivity
    have hl0 : (0 : ℝ) ≤ ell N := by positivity
    have hA : (⌈c1⌉₊ : ℝ) ≤ ((⌈c1⌉₊ + 2 * C + 10 : ℕ) : ℝ) := by push_cast; linarith
    refine ⟨?_, ?_, ?_⟩
    · have : (Hrec (keyData x C) (params x) : ℝ) ≤
          ((⌈c1⌉₊ + 2 * C + 10 : ℕ) : ℝ) * ((N + 1) * lam N) := by
        calc _ ≤ c1 * N * lam N := hH
          _ ≤ (⌈c1⌉₊ : ℝ) * N * lam N := by gcongr
          _ ≤ ((⌈c1⌉₊ + 2 * C + 10 : ℕ) : ℝ) * ((N + 1) * lam N) := by
              rw [mul_assoc]; gcongr; linarith
      exact_mod_cast this
    · have : (Mtr (keyData x C) (params x) : ℝ) ≤ ((⌈c1⌉₊ + 2 * C + 10 : ℕ) : ℝ) * (N + 1) := by
        calc _ ≤ c1 * N := hM
          _ ≤ (⌈c1⌉₊ : ℝ) * N := by gcongr
          _ ≤ _ := by gcongr; linarith
      exact_mod_cast this
    · have : (wNu (keyData x C) (params x) : ℝ) ≤ ((⌈c1⌉₊ + 2 * C + 10 : ℕ) : ℝ) * ell N := by
        calc _ ≤ c1 * ell N := hW
          _ ≤ (⌈c1⌉₊ : ℝ) * ell N := by gcongr
          _ ≤ _ := by gcongr
      exact_mod_cast this
  · have hN0 : N = 0 := by omega
    have hn0 : x.I0.n0 = 0 := by omega
    have hr0 : (keyData x C).r' = 0 := by rw [hN0] at hr'N; simpa using hr'N
    have hn1 : (keyData x C).n = 1 := by rw [hn, hn0]
    have hP : params x = GParams.std 1 0 := by
      show GParams.std (ell x.Ngen) x.Ngen = _
      rw [← hNdef, hN0, ell0]
    have hh : (params x).h = 0 := by rw [hP]; exact hStd1
    have hmR : mRet (keyData x C) (params x) = 0 := by unfold mRet; rw [hh]; simp
    have hD1 : (keyData x C).D ≤ C + 2 := by rw [hN0, ell0] at hD; simpa using hD
    rw [hN0, lam0, ell0]
    refine ⟨?_, ?_, ?_⟩
    · unfold Hrec
      rw [hh, hmR, hr0, hn1]
      have hV : Vmax (keyData x C) (params x) = 1 := by unfold Vmax; rw [hmR, hr0, hn1]
      rw [hV]
      have h3 : ⌈((1 : ℕ) : ℝ) * Real.logb 2 3⌉₊ ≤ 2 := by
        rw [Nat.ceil_le]
        have : Real.logb 2 3 ≤ 2 := by
          rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
        push_cast; linarith
      have h4 : Nat.clog 2 ((keyData x C).D + 1) ≤ (keyData x C).D + 1 := Enc8Blocks.clog_lt_self _
      simp only [range_zero, sum_empty, zero_add, zero_mul, mul_one]
      omega
    · unfold Mtr; rw [hmR, hr0, hn1]; simp
    · have hVp : VpotMax (keyData x C) (params x) = 1 := by
        unfold VpotMax; rw [hh, hr0, hn1]; simp
      unfold wNu; rw [hVp]
      have : Nat.clog 2 (1 + 1) = 1 := by
        rw [Nat.clog_of_two_le (by norm_num) (by norm_num)]; simp
      rw [this]; omega

section Inst

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

lemma kstar_mul_clog (hb : b ∈ extBranches (keyData x C) (params x)) :
    (params x).kstar * Nat.clog 2 (M0 (params x) b + 1) ≤ 16 * x.Ngen := by
  set N := x.Ngen with hNdef
  set ℓ := ell N
  by_cases hN : 1 ≤ N
  · have hNn : x.I0.n0 ≤ N := by simp [N, RedInput.Ngen]
    have hℓ2 : 2 ≤ ℓ := Enc8Numbers.ell_ge hN
    have hℓN : ℓ ≤ N + 2 := Enc8Blocks.clog_lt_self _
    have hM0 : M0 (params x) b ≤ (2 * x.I0.n0 + 1) * ℓ ^ 2 := Enc8Blocks.M0_le hb
    have hclog : Nat.clog 2 (M0 (params x) b + 1) ≤ 4 * ℓ := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      have h1 : 2 * x.I0.n0 + 1 < 2 ^ (ℓ + 1) := by
        have : N + 2 ≤ 2 ^ ℓ := Enc8Numbers.N_le_ell; rw [pow_succ]; omega
      have h2 : ℓ ^ 2 ≤ 2 ^ (2 * ℓ) := by
        have := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := ℓ)).le 2
        rwa [← pow_mul, mul_comm] at this
      have h3 : (2 * x.I0.n0 + 1) * ℓ ^ 2 + 1 ≤ 2 ^ (ℓ + 1) * 2 ^ (2 * ℓ) := by
        have : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ (by omega)
        have := Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h1)) h2
        nlinarith
      calc M0 (params x) b + 1 ≤ 2 ^ (ℓ + 1) * 2 ^ (2 * ℓ) := by omega
        _ = 2 ^ (3 * ℓ + 1) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ (4 * ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hk1 : (params x).kstar * ℓ ≤ N + ℓ - 1 := Nat.div_mul_le_self _ _
    calc (params x).kstar * Nat.clog 2 (M0 (params x) b + 1) ≤ (params x).kstar * (4 * ℓ) :=
          Nat.mul_le_mul_left _ hclog
      _ = 4 * ((params x).kstar * ℓ) := by ring
      _ ≤ 16 * N := by omega
  · have hN0 : N = 0 := by omega
    have : (params x).kstar = 0 := by
      show (x.Ngen + ell x.Ngen - 1) / ell x.Ngen = 0
      rw [← hNdef, hN0, ell0]
    rw [this]; simp

lemma ell_pos' (N : ℕ) : 1 ≤ ell N := by
  unfold ell; exact Nat.clog_pos (by norm_num) (by omega)

lemma kstar_le (x : RedInput) : (params x).kstar ≤ x.Ngen + 1 := by
  show (x.Ngen + ell x.Ngen - 1) / ell x.Ngen ≤ x.Ngen + 1
  have hℓ := ell_pos' x.Ngen
  have h1 : x.Ngen ≤ x.Ngen * ell x.Ngen := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : (x.Ngen + 1) * ell x.Ngen = x.Ngen * ell x.Ngen + ell x.Ngen := by ring
  have : (x.Ngen + ell x.Ngen - 1) / ell x.Ngen < x.Ngen + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  omega

lemma h_le' (x : RedInput) : (params x).h ≤ 2 * lam x.Ngen := by
  by_cases hN : 1 ≤ x.Ngen
  · exact Enc8Numbers.h_le hN
  · have hN0 : x.Ngen = 0 := by omega
    show hStd (ell x.Ngen) ≤ _
    rw [hN0, ell0, hStd1]; exact Nat.zero_le _

lemma lam_le' (N : ℕ) : lam N ≤ N * lam N + 1 := by
  by_cases hN : 1 ≤ N
  · have := Nat.le_mul_of_pos_left (lam N) (by omega : 0 < N); omega
  · have hN0 : N = 0 := by omega
    rw [hN0, lam0]

lemma clog_dc_le (hb : b ∈ extBranches (keyData x C) (params x)) :
    Nat.clog 2 (3 * dc (P := params x) b + 1) ≤ 3 * lam x.Ngen + 4 := by
  set N := x.Ngen with hNdef
  set ℓ := ell N
  set k := (params x).kstar
  by_cases hN : 1 ≤ N
  · have hNn : x.I0.n0 ≤ N := by simp [N, RedInput.Ngen]
    have hℓ := ell_pos' N
    have hM0 : M0 (params x) b ≤ (2 * x.I0.n0 + 1) * ℓ ^ 2 := Enc8Blocks.M0_le hb
    have hk : k = (N + ℓ - 1) / ℓ := rfl
    have hkℓ : N ≤ ℓ * k := by
      have h1 := Nat.div_add_mod (N + ℓ - 1) ℓ
      have h2 := Nat.mod_lt (N + ℓ - 1) (by omega : ℓ > 0)
      rw [← hk] at h1
      omega
    have hk1 : 1 ≤ k := by
      by_contra h
      have : k = 0 := by omega
      rw [this] at hkℓ; omega
    have hdc : dc (P := params x) b * k ≤ M0 (params x) b + k - 1 := Nat.div_mul_le_self _ _
    have hM3 : M0 (params x) b ≤ 3 * N * ℓ ^ 2 := by
      refine hM0.trans (Nat.mul_le_mul_right _ (by omega))
    have hN3 : 3 * N * ℓ ^ 2 ≤ k * (3 * ℓ ^ 3) := by
      have := Nat.mul_le_mul_right (3 * ℓ ^ 2) hkℓ
      calc 3 * N * ℓ ^ 2 = N * (3 * ℓ ^ 2) := by ring
        _ ≤ ℓ * k * (3 * ℓ ^ 2) := this
        _ = k * (3 * ℓ ^ 3) := by ring
    have hdc2 : dc (P := params x) b ≤ 3 * ℓ ^ 3 + 1 := by
      refine Nat.le_of_mul_le_mul_right (c := k) ?_ (by omega)
      have e : (3 * ℓ ^ 3 + 1) * k = k * (3 * ℓ ^ 3) + k := by ring
      omega
    have hℓL : ℓ ≤ 2 ^ lam N := by
      have := Enc8Numbers.two_ell_le (N := N); omega
    have hℓ3 : ℓ ^ 3 ≤ 2 ^ (3 * lam N) := by
      rw [pow_mul']; exact Nat.pow_le_pow_left hℓL 3
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have h2p : 1 ≤ 2 ^ (3 * lam N) := Nat.one_le_two_pow
    calc 3 * dc (P := params x) b + 1 ≤ 16 * 2 ^ (3 * lam N) := by omega
      _ = 2 ^ (3 * lam N + 4) := by rw [pow_add]; ring
  · have hN0 : N = 0 := by omega
    have hk0 : k = 0 := by
      show (x.Ngen + ell x.Ngen - 1) / ell x.Ngen = 0
      rw [← hNdef, hN0, ell0]
    have : dc (P := params x) b = 0 := by
      show (M0 (params x) b + k - 1) / k = 0
      rw [hk0, Nat.div_zero]
    rw [this]; simp

lemma lgt_real (Lm Y d K : ℕ) (hY1 : 1 ≤ Y) (hL : Lm ≤ 3 * d * Y) (hd : 3 * d + 1 ≤ 2 ^ K) :
    ⌈(Y : ℝ) * Real.logb 2 (Real.exp 1 * ((Lm : ℝ) + Y) / Y)⌉₊ ≤ Y * (K + 2) := by
  rw [Nat.ceil_le]
  push_cast
  have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
  have hLR : (Lm : ℝ) ≤ 3 * d * Y := by exact_mod_cast hL
  have hd2 : (3 * (d : ℝ) + 1) ≤ (2 : ℝ) ^ K := by exact_mod_cast hd
  have hz : Real.exp 1 * ((Lm : ℝ) + Y) / Y ≤ 2 ^ (K + 2) := by
    rw [div_le_iff₀ (by linarith)]
    have he := Real.exp_one_lt_d9
    have h1 : (Lm : ℝ) + Y ≤ (3 * d + 1) * Y := by linarith
    have h2 : (0 : ℝ) ≤ (Lm : ℝ) + Y := by positivity
    have h3 : (3 * (d : ℝ) + 1) * Y ≤ 2 ^ K * Y := mul_le_mul_of_nonneg_right hd2 (by linarith)
    have h4 : (0 : ℝ) ≤ 2 ^ K * Y := by positivity
    have e : (2 : ℝ) ^ (K + 2) * Y = 4 * (2 ^ K * Y) := by rw [pow_add]; ring
    rw [e]
    have : Real.exp 1 * ((Lm : ℝ) + Y) ≤ 3 * ((3 * d + 1) * Y) :=
      mul_le_mul (by linarith) h1 h2 (by norm_num)
    linarith
  have hzpos : 0 < Real.exp 1 * ((Lm : ℝ) + Y) / Y := by positivity
  have hlog : Real.logb 2 (Real.exp 1 * ((Lm : ℝ) + Y) / Y) ≤ (K + 2 : ℕ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hzpos, Real.rpow_natCast]
    exact hz
  push_cast at hlog
  exact mul_le_mul_of_nonneg_left hlog (by linarith)

/-- The log term of `H_pf`. -/
lemma lgt_le (hb : b ∈ extBranches (keyData x C) (params x)) (ctr μ : ℕ) :
    let nm := nums (P := params x) ctr b μ
    ⌈(nm.Ymax : ℝ) * Real.logb 2 (Real.exp 1 * ((Lmax (P := params x) b : ℝ) + nm.Ymax) /
      nm.Ymax)⌉₊ ≤ nm.Ymax * (3 * lam x.Ngen + 6) := by
  intro nm
  have eY : nm.Ymax = nm.H' + nrw (P := params x) b + (nm.Rtr + Mtr (keyData x C) (params x) *
      lamNu (keyData x C) (params x)) := rfl
  have eR : nm.Rtr = 2 * (nm.H' + 4 * Mtr (keyData x C) (params x) + 4) := rfl
  have eH : nm.H' = Hb (P := params x) b + μ := rfl
  have hY1 : 1 ≤ nm.Ymax := by omega
  have hL : Lmax (P := params x) b ≤ 3 * dc (P := params x) b * nm.Ymax := by
    show nrw (P := params x) b * dc (P := params x) b ≤ _
    have h1 : nrw (P := params x) b ≤ 3 * nm.Ymax := by
      have : nrw (P := params x) b ≤ 3 * (Hb (P := params x) b + 2) := by
        unfold nrw; split_ifs <;> omega
      omega
    calc nrw (P := params x) b * dc (P := params x) b ≤ 3 * nm.Ymax * dc (P := params x) b :=
          Nat.mul_le_mul_right _ h1
      _ = 3 * dc (P := params x) b * nm.Ymax := by ring
  have hc := clog_dc_le hb
  have hd : 3 * dc (P := params x) b + 1 ≤ 2 ^ (3 * lam x.Ngen + 4) :=
    (Nat.le_pow_clog (by norm_num : 1 < 2) _).trans (Nat.pow_le_pow_right (by norm_num) hc)
  exact lgt_real _ _ _ _ hY1 hL hd

lemma lamNu_le {A : ℕ} (h : wNu (keyData x C) (params x) ≤ A * ell x.Ngen) :
    lamNu (keyData x C) (params x) ≤ A + lam x.Ngen := by
  unfold lamNu
  rw [Nat.clog_le_iff_le_pow (by norm_num), pow_add]
  have h1 : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
  have h2 := Enc8Numbers.two_ell_le (N := x.Ngen)
  calc 2 * wNu (keyData x C) (params x) ≤ A * (2 * ell x.Ngen) := by
        have := Nat.mul_le_mul_left 2 h; linarith
    _ ≤ 2 ^ A * 2 ^ lam x.Ngen := Nat.mul_le_mul h1 h2

end Inst

set_option maxHeartbeats 1000000 in
/-- **Part (iv) of `enc:final-sum`**: the orders of the numbers. -/
theorem orders_iv : ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ (x : RedInput), x.Hyp B C →
    NF.Defined x →
    ∀ ctr : ℕ, TrBound (keyData x C) (params x) ctr → ∀ b ∈ extBranches (keyData x C) (params x),
      let nm := nums (P := params x) ctr b x.μ'
      let N := x.Ngen
      (nm.EG : ℝ) ≤ c * (ctr + 1) * (N * lam N ^ 2 + lam N * x.μ' + 1) ∧
      (nm.KG : ℝ) ≤ c * (ctr + 1) * (N * lam N ^ 2 + lam N * x.μ' + 1) ∧
      (nm.qmax : ℝ) ≤ c * (N * lam N + x.μ' + 1) ∧
      (wNu (keyData x C) (params x) : ℝ) ≤ c * ell N := by
  intro B C _ hC
  obtain ⟨A, hA⟩ := basic_A B C hC
  refine ⟨2 ^ 20 * ((A : ℝ) + 1) ^ 2, by positivity, ?_⟩
  intro x hx _ ctr _ b hb nm N
  obtain ⟨hH, hM, hW⟩ := hA x hx
  set L := lam x.Ngen
  set Mt := Mtr (keyData x C) (params x)
  set lN := lamNu (keyData x C) (params x)
  set lgt := ⌈(nm.Ymax : ℝ) * Real.logb 2 (Real.exp 1 * ((Lmax (P := params x) b : ℝ) + nm.Ymax) /
    nm.Ymax)⌉₊ with hlgt
  have hks := kstar_mul_clog hb
  have hkN := kstar_le x
  have hhL := h_le' x
  have hLi := lam_le' x.Ngen
  have hL1 := lam_pos x.Ngen
  have hlg : lgt ≤ nm.Ymax * (3 * L + 6) := lgt_le hb ctr x.μ'
  have hlN := lamNu_le hW
  -- equations of the numbers
  have eHb : Hb (P := params x) b = Hrec (keyData x C) (params x) +
      (params x).kstar * Nat.clog 2 (M0 (params x) b + 1) := rfl
  have eH : nm.H' = Hb (P := params x) b + x.μ' := rfl
  have eR : nm.Rtr = 2 * (nm.H' + 4 * Mt + 4) := rfl
  have eQ : nm.Q' = nm.Rtr + Mt * lN := rfl
  have eY : nm.Ymax = nm.H' + nrw (P := params x) b + nm.Q' := rfl
  have eq : nm.qmax = (params x).kstar - 1 + nm.Ymax := rfl
  have eP : nm.Hpf = nm.H' + 2 * nm.Rtr + Mt * (lN + 3) + 2 * nm.Ymax + lgt +
      nm.qmax * (ctr * L + 1) := rfl
  have eM : nm.Mpf = 2 * 10 * ((params x).h + 1) * nm.qmax := rfl
  have eRp : nm.Rpf = 2 * (nm.Hpf + 4 * nm.Mpf + 4) := rfl
  have eE : nm.EG = nm.Q' + nm.Rpf + nm.qmax * ctr * L := rfl
  have eK : nm.KG = nm.Hpf + 2 * nm.Rtr + Mt * (2 * lN + 1) + 3 * nm.Rpf + 2 * nm.qmax * ctr * L +
      nm.Mpf := rfl
  have hnrw : nrw (P := params x) b ≤ 3 * (Hb (P := params x) b + 2) := by
    unfold nrw; split_ifs <;> omega
  have hq : nm.qmax ≤ (params x).kstar + nm.Ymax := by omega
  have hHb : Hb (P := params x) b ≤ A * ((x.Ngen + 1) * L) + 16 * x.Ngen := by omega
  have key := orders_arith (x.Ngen : ℝ) (L : ℝ) (x.μ' : ℝ) (ctr : ℝ) (A : ℝ) (Hb (P := params x) b : ℝ)
    (Mt : ℝ) (lN : ℝ) ((params x).h : ℝ) ((params x).kstar : ℝ) (nm.H' : ℝ) (nm.Rtr : ℝ) (nm.Q' : ℝ)
    (nrw (P := params x) b : ℝ) (nm.Ymax : ℝ) (nm.qmax : ℝ) (lgt : ℝ) (nm.Hpf : ℝ) (nm.Mpf : ℝ)
    (nm.Rpf : ℝ) (nm.EG : ℝ) (nm.KG : ℝ) (by positivity) (by exact_mod_cast hL1) (by positivity)
    (by positivity) (by positivity) (by exact_mod_cast hLi) (by exact_mod_cast hHb)
    (by exact_mod_cast hM) (by positivity) (by exact_mod_cast hlN) (by positivity)
    (by exact_mod_cast hhL) (by positivity) (by exact_mod_cast hkN)
    (by rw [eH]; push_cast; ring) (by rw [eR]; push_cast; ring) (by rw [eQ]; push_cast; ring)
    (by exact_mod_cast hnrw) (by rw [eY]; push_cast; ring) (by exact_mod_cast hq) (by positivity)
    (by exact_mod_cast hlg) (by rw [eP]; push_cast; ring) (by rw [eM]; push_cast; ring)
    (by rw [eRp]; push_cast; ring) (by rw [eE]; push_cast; ring) (by rw [eK]; push_cast; ring)
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨k1, k2, k3, ?_⟩
  show (wNu (keyData x C) (params x) : ℝ) ≤ 2 ^ 20 * ((A : ℝ) + 1) ^ 2 * ell x.Ngen
  have hW' : (wNu (keyData x C) (params x) : ℝ) ≤ A * ell x.Ngen := by exact_mod_cast hW
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hAc : (A : ℝ) ≤ 2 ^ 20 * ((A : ℝ) + 1) ^ 2 := by
    have h1 : (A : ℝ) ≤ ((A : ℝ) + 1) ^ 2 := by nlinarith only [hA0]
    have h2 : (0 : ℝ) ≤ ((A : ℝ) + 1) ^ 2 := by positivity
    linarith
  have : (A : ℝ) * ell x.Ngen ≤ 2 ^ 20 * ((A : ℝ) + 1) ^ 2 * ell x.Ngen :=
    mul_le_mul_of_nonneg_right hAc (by positivity)
  linarith

end PaperII.Batch8.G.Enc8Final
