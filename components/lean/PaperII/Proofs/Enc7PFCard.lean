import PaperII.Proofs.Enc7PFReal
import PaperII.Proofs.Enc7PFOuter

/-! `enc:parameters-fixed`: the outer indices take `O(N/ℓ + N^{1/2} λ log(N + μ'))` bits. -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

variable {x : RedInput}

/-! ### Exponents of two -/

variable (x) in
/-- `G = c_0 + Cℓ`, with `|V(Γ)| + 1 ≤ 2^G`. -/
abbrev GG (B C : ℕ) : ℕ := c0 B + C * LL x

lemma nV_le_G {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) : nV x + 1 ≤ 2 ^ GG x B C :=
  nV_succ_le x hC h

lemma D2_le {C : ℕ} (hC : 1 ≤ C) : D x C + 2 ≤ 2 ^ ((C + 2) * LL x + 1) := by
  have := D_le x hC
  have h := Nat.lt_two_pow_self (n := D x C)
  calc D x C + 2 ≤ 2 ^ D x C + 1 := by omega
    _ ≤ 2 ^ (D x C + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := D x C); omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma M1_le_nV : M1 x ≤ 2 * nV x := by
  have := nV_eq x; unfold M1; omega

variable (x) in
/-- The exponent `E_0 = 6G + 2(C + 2)ℓ + 4`. -/
abbrev E0 (B C : ℕ) : ℕ := 6 * GG x B C + 2 * ((C + 2) * LL x) + 4

lemma cand_types {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) :
    Fintype.card (Fin (nV x) × Fin (nV x + 1) × Bool) + 1 ≤ 2 ^ E0 x B C ∧
    Fintype.card (RCut x C) + 1 ≤ 2 ^ E0 x B C ∧
    Fintype.card (RComp x C) + 1 ≤ 2 ^ E0 x B C ∧
    Fintype.card (Fin (nV x) × (Fin (D x C) → Fin 4)) + 1 ≤ 2 ^ E0 x B C := by
  have hG := nV_le_G hC h
  have hD := D2_le (x := x) hC
  have hM := M1_le_nV (x := x)
  set G := GG x B C
  set g := 2 ^ G with hg
  set d := 2 ^ ((C + 2) * LL x + 1) with hd
  have hgpos : 1 ≤ g := Nat.one_le_two_pow
  have hdpos : 1 ≤ d := Nat.one_le_two_pow
  have hnV : nV x ≤ g := by omega
  have hM' : M1 x ≤ 2 * g := by omega
  have hE : 2 ^ E0 x B C = g ^ 6 * (d ^ 2 * 4) := by
    rw [hg, hd, ← pow_mul, ← pow_mul]
    unfold E0
    rw [show 6 * GG x B C + 2 * ((C + 2) * LL x) + 4 = G * 6 + (((C + 2) * LL x + 1) * 2 + 2) by
      ring]
    rw [pow_add, pow_add]; ring
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun]
  rw [hE]
  have hg2 : g ^ 2 ≤ g ^ 6 := Nat.pow_le_pow_right hgpos (by norm_num)
  have hd1 : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ hdpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : nV x * (nV x + 1) * 2 ≤ g * g * 2 := by
      have := Nat.mul_le_mul hnV (show nV x + 1 ≤ g by omega); omega
    nlinarith
  · have h1 : (D x C + 2) * (M1 x * (nV x * (nV x * (nV x * nV x)))) ≤ d * (2 * g * g ^ 4) := by
      apply Nat.mul_le_mul (by omega)
      apply Nat.mul_le_mul hM'
      calc nV x * (nV x * (nV x * nV x)) ≤ g * (g * (g * g)) :=
            Nat.mul_le_mul hnV (Nat.mul_le_mul hnV (Nat.mul_le_mul hnV hnV))
        _ = g ^ 4 := by ring
    have h2 : g ^ 5 ≤ g ^ 6 := Nat.pow_le_pow_right hgpos (by norm_num)
    have h3 : d ≤ d ^ 2 := by nlinarith
    nlinarith
  · have h1 : nV x * (nV x * (nV x * ((D x C + 2) * M1 x))) ≤ g * (g * (g * (d * (2 * g)))) :=
      Nat.mul_le_mul hnV (Nat.mul_le_mul hnV (Nat.mul_le_mul hnV (Nat.mul_le_mul (by omega) hM')))
    have h2 : g ^ 4 ≤ g ^ 6 := Nat.pow_le_pow_right hgpos (by norm_num)
    have h3 : d ≤ d ^ 2 := by nlinarith
    nlinarith
  · have h4D : 4 ^ D x C ≤ d ^ 2 := by
      rw [hd, ← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by have := D_le x hC; nlinarith)
    have h1 : nV x * 4 ^ D x C ≤ g * d ^ 2 := Nat.mul_le_mul hnV h4D
    have h2 : g ≤ g ^ 6 := Nat.le_self_pow (by norm_num) _
    nlinarith

theorem candSet_pow {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) :
    (candSet x C).card ≤ 2 ^ (8 * E0 x B C * h0 x) := by
  have hBe : 0 < Be x := by unfold Be; rw [ellR_eq]; have := LL_pos x; positivity
  obtain ⟨h1, h2, h3, h4⟩ := cand_types hC h
  refine (candSet_card hBe).trans ?_
  set E := 2 ^ E0 x B C
  calc _ ≤ E ^ h0 x * (E ^ h0 x * (E ^ (4 * h0 x) * E ^ (2 * h0 x))) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.mul_le_mul (Nat.pow_le_pow_left h2 _)
          (Nat.mul_le_mul (Nat.pow_le_pow_left h3 _) (Nat.pow_le_pow_left h4 _)))
    _ = 2 ^ (8 * E0 x B C * h0 x) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_mul]; congr 1; ring

variable (x) in
/-- The exponent of the subtotals. -/
abbrev ESub (B C : ℕ) : ℕ := 3 * GG x B C + 2 * C + 5 + 3 * LL x

lemma subB_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) : subB x C + 1 ≤ 2 ^ ESub x B C := by
  have hG := nV_le_G hC h
  have hw := wν_le x hC h
  have hlν := lν_le x hC h
  have hlam := lam_le_LL (x := x)
  have hD := D_le x hC
  have hL := LL_pos x
  set G := GG x B C
  set l := LL x
  have hBe : Be x = l ^ 2 := by unfold Be; rw [ellR_eq]
  have hl3 : 1 ≤ l ^ 3 := Nat.one_le_pow _ _ hL
  have hS : wν x + lν x + D x C * Be x + 1 ≤ (2 * G + 2 * C + 5) * l ^ 3 := by
    have h1 : D x C * Be x ≤ (C + 2) * l ^ 3 := by
      rw [hBe, show (C + 2) * l ^ 3 = (C + 2) * l * l ^ 2 by ring]
      exact Nat.mul_le_mul_right _ hD
    have h2 : l ≤ l ^ 3 := Nat.le_self_pow (by norm_num) _
    have hw' : wν x ≤ G := hw
    have hlν' : lν x ≤ G + C + l + 1 := by
      have : c0 B ≤ G := Nat.le_add_right _ _
      omega
    have hA1 : 2 * G + C + l + 2 ≤ (2 * G + C + 3) * l ^ 3 := by
      have := Nat.le_mul_of_pos_right (2 * G + C + 2) hl3
      have e : (2 * G + C + 3) * l ^ 3 = (2 * G + C + 2) * l ^ 3 + l ^ 3 := by ring
      omega
    calc wν x + lν x + D x C * Be x + 1 ≤ (2 * G + C + l + 2) + (C + 2) * l ^ 3 := by omega
      _ ≤ (2 * G + C + 3) * l ^ 3 + (C + 2) * l ^ 3 := by omega
      _ = (2 * G + 2 * C + 5) * l ^ 3 := by ring
  have hK : 2 * G + 2 * C + 5 ≤ 2 ^ (2 * G + 2 * C + 5) := (Nat.lt_two_pow_self).le
  have hl : l ^ 3 ≤ 2 ^ (3 * l) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 3
  unfold subB
  calc nV x * (wν x + lν x + D x C * Be x + 1) + 1
      ≤ (nV x + 1) * ((2 * G + 2 * C + 5) * l ^ 3) := by
        have := Nat.mul_le_mul_left (nV x) hS
        have : 1 ≤ (2 * G + 2 * C + 5) * l ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith
    _ ≤ 2 ^ G * (2 ^ (2 * G + 2 * C + 5) * 2 ^ (3 * l)) :=
        Nat.mul_le_mul hG (Nat.mul_le_mul hK hl)
    _ = 2 ^ ESub x B C := by
        rw [← pow_add, ← pow_add]; congr 1; show _ = 3 * G + 2 * C + 5 + 3 * l; ring

/-- `Q_p = N + μ' + 2`. -/
abbrev Qp (x : RedInput) : ℕ := x.Nfix + x.μ' + 2

lemma LL_le_N : LL x ≤ x.Nfix + 1 := by
  have := clog_succ_le_self (x.I0.n0 + x.I0.r + 1)
  rw [show x.I0.n0 + x.I0.r + 1 + 1 = x.I0.n0 + x.I0.r + 2 by ring] at this
  unfold LL ell RedInput.Nfix
  omega

/-- The constant `K₇`. -/
def c9 (B C : ℕ) : ℕ := Nat.clog 2 (9 * KN B C)

/-- The constant `K₇`. -/
def K7 (B C : ℕ) : ℕ := 6 + 2 * c9 B C

lemma cntlen_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) :
    (cntMax x 0 + cntMax x 1 + cntMax x 2 + 1) * (lenMax x C 0 + lenMax x C 1 + lenMax x C 2 + 1)
      ≤ Qp x ^ K7 B C := by
  have hNB := NB_le hC h (J_sq_le (x := x))
  have hl := lam_pos x
  have hlam := lam_le_LL (x := x)
  have hLN := LL_le_N (x := x)
  have hK := Kmax_le (x := x)
  have hdd : dd x ≤ Kmax x + 1 := by
    show Nat.log 2 (Be x) / ℓ0 x + 1 ≤ Kmax x + 1
    have := Nat.div_le_self (Nat.log 2 (Be x)) (ℓ0 x); unfold Kmax; omega
  set Q := Qp x
  have hQ2 : 2 ≤ Q := by unfold Q Qp; omega
  have hlQ : x.lamR ≤ Q := by unfold Q Qp; omega
  have hd1 : dd x + 1 ≤ 4 * Q := by omega
  have hA : AA x ≤ 2 * Q ^ 2 := by
    unfold AA
    have : (x.Nfix + 1) * x.lamR ≤ Q * Q := Nat.mul_le_mul (by unfold Q Qp; omega) hlQ
    have : x.μ' ≤ Q := by unfold Q Qp; omega
    nlinarith
  have hY : (dd x + 1) * AA x ≤ 8 * Q ^ 3 := by
    calc (dd x + 1) * AA x ≤ (4 * Q) * (2 * Q ^ 2) := Nat.mul_le_mul hd1 hA
      _ = 8 * Q ^ 3 := by ring
  have hKN : 1 ≤ KN B C := Nat.one_le_iff_ne_zero.2 (by unfold KN; positivity)
  have hcM : cntMax x 0 + cntMax x 1 + cntMax x 2 ≤ KN B C * (8 * Q ^ 3) := by
    have := Nat.mul_le_mul_left (KN B C) hY
    unfold NB at hNB; omega
  have hlM : lenMax x C 0 + lenMax x C 1 + lenMax x C 2 ≤ KN B C * (8 * Q ^ 3) := by
    have := Nat.mul_le_mul_left (KN B C) hY
    unfold NB at hNB; omega
  set M := KN B C * (8 * Q ^ 3)
  have hM1 : M + 1 ≤ 9 * KN B C * Q ^ 3 := by
    have : 1 ≤ KN B C * Q ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
    unfold M; nlinarith
  have hc5 : 9 * KN B C ≤ 2 ^ c9 B C := Nat.le_pow_clog (by norm_num) _
  have hc5' : 2 ^ c9 B C ≤ Q ^ c9 B C :=
    Nat.pow_le_pow_left hQ2 _
  calc _ ≤ (M + 1) * (M + 1) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (9 * KN B C * Q ^ 3) * (9 * KN B C * Q ^ 3) := Nat.mul_le_mul hM1 hM1
    _ ≤ (Q ^ c9 B C * Q ^ 3) * (Q ^ c9 B C * Q ^ 3) := by
        have := Nat.mul_le_mul_right (Q ^ 3) (hc5.trans hc5')
        exact Nat.mul_le_mul this this
    _ = Q ^ K7 B C := by
        rw [K7, ← pow_add, ← pow_add, show c9 B C + 3 + (c9 B C + 3) = 6 + 2 * c9 B C by omega]

theorem AB_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) :
    AB x C ≤ 2 ^ (ESub x B C * (J x * 4)) * Qp x ^ (K7 B C * CH x) := by
  calc AB x C ≤ (2 ^ ESub x B C) ^ (J x * 4) * (Qp x ^ K7 B C) ^ CH x :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (subB_le hC h) _)
          (Nat.pow_le_pow_left (cntlen_le hC h) _)
    _ = _ := by rw [← pow_mul, ← pow_mul]

/-! ### Real estimates -/

/-- `L = log₂(N + μ' + 2)`. -/
noncomputable abbrev LQ (x : RedInput) : ℝ := Real.logb 2 ((x.Nfix : ℝ) + x.μ' + 2)

lemma LQ_ge_one : 1 ≤ LQ x := by
  rw [LQ, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  norm_num; positivity

lemma LL_le_LQ : (LL x : ℝ) ≤ LQ x + 1 := by
  have h := MessagesProof.clog_le (x.I0.n0 + x.I0.r + 2) (by omega)
  have h2 : Real.logb 2 ((x.I0.n0 + x.I0.r + 2 : ℕ) : ℝ) ≤ LQ x := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    unfold RedInput.Nfix; push_cast; have : (0 : ℝ) ≤ x.I0.m0 := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ x.μ' := Nat.cast_nonneg _
    linarith
  unfold LL ell
  linarith

lemma F1 : (LL x : ℝ) ≤ Real.sqrt x.Nfix * x.lamR * LQ x + 2 := by
  have hL := LQ_ge_one (x := x)
  have hl : (1 : ℝ) ≤ x.lamR := by exact_mod_cast lam_pos x
  rcases Nat.eq_zero_or_pos x.Nfix with h0 | h0
  · have hn : x.I0.n0 + x.I0.r = 0 := by unfold RedInput.Nfix at h0; omega
    have : LL x = 1 := by unfold LL ell; rw [hn]; norm_num
    rw [this]; push_cast
    have : 0 ≤ Real.sqrt x.Nfix * x.lamR * LQ x := by positivity
    linarith
  · have hs : (1 : ℝ) ≤ Real.sqrt x.Nfix := by
      rw [Real.one_le_sqrt]; exact_mod_cast h0
    have := LL_le_LQ (x := x)
    have : LQ x ≤ Real.sqrt x.Nfix * x.lamR * LQ x := by
      have : 1 ≤ Real.sqrt x.Nfix * x.lamR := by nlinarith
      nlinarith
    linarith

lemma F2 : (J x : ℝ) * LL x ≤ 4 * Real.sqrt x.Nfix * x.lamR * LQ x + 2 := by
  have hL := LQ_ge_one (x := x)
  have hl : (1 : ℝ) ≤ x.lamR := by exact_mod_cast lam_pos x
  by_cases hJ : J x = 1
  · rw [hJ]; push_cast
    have := F1 (x := x)
    have : 0 ≤ Real.sqrt x.Nfix * x.lamR * LQ x := by positivity
    linarith
  · obtain ⟨-, -, hJ2⟩ := J_two hJ
    have h1 := LL_le_LQ (x := x)
    have hs : 0 ≤ Real.sqrt x.Nfix := Real.sqrt_nonneg _
    have hJ0 : (0 : ℝ) ≤ J x := Nat.cast_nonneg _
    have hll : (0 : ℝ) ≤ LL x := Nat.cast_nonneg _
    calc (J x : ℝ) * LL x ≤ (2 * Real.sqrt x.Nfix) * (2 * LQ x) :=
          mul_le_mul hJ2 (by linarith) hll (by positivity)
      _ = 4 * Real.sqrt x.Nfix * 1 * LQ x := by ring
      _ ≤ 4 * Real.sqrt x.Nfix * x.lamR * LQ x := by gcongr
      _ ≤ _ := by linarith

lemma F3 : (CH x : ℝ) ≤ 20 * Real.sqrt x.Nfix * x.lamR := by
  have hl : (1 : ℝ) ≤ x.lamR := by exact_mod_cast lam_pos x
  unfold CH
  split_ifs with hJ
  · push_cast; positivity
  · obtain ⟨-, hJJ, -⟩ := J_two hJ
    have hK : (Kmax x : ℝ) ≤ 2 * x.lamR := by exact_mod_cast Kmax_le (x := x)
    push_cast
    have hs : 0 ≤ Real.sqrt x.Nfix := Real.sqrt_nonneg _
    calc (J x : ℝ) * J x * (Kmax x + 3) ≤ (4 * Real.sqrt x.Nfix) * (5 * x.lamR) :=
          mul_le_mul hJJ (by linarith) (by positivity) (by positivity)
      _ = _ := by ring

lemma final_arith {A Bt Ct KE KB b2 K7 W l s lam L : ℝ} (hKE : 0 ≤ KE) (hKB : 0 ≤ KB)
    (hK7 : 0 ≤ K7) (hb2 : 1 ≤ b2) (hW : 0 ≤ W) (hsl : 0 ≤ s * lam * L)
    (hF1 : l ≤ s * lam * L + 2)
    (ta : A ≤ 640 * KE * b2 * (W + 1) + 8 * KE * l) (tb : Bt ≤ 4 * KB * (4 * s * lam * L + 2))
    (tc : Ct ≤ K7 * (20 * s * lam) * L) :
    A + Bt + Ct ≤ (700 * KE * b2 + 30 * KB + 20 * K7) * (W + s * lam * L + 1) := by
  set T := s * lam * L with hT
  have tc' : Ct ≤ 20 * (K7 * T) := by rw [hT]; linarith [tc, show K7 * (20 * s * lam) * L = 20 * (K7 * (s * lam * L)) by ring]
  have hb0 : 0 ≤ b2 := by linarith
  have e1 : KE * l ≤ KE * (T + 2) := mul_le_mul_of_nonneg_left hF1 hKE
  have e2 : KE * T ≤ KE * b2 * T := by
    have := mul_le_mul_of_nonneg_left hb2 (mul_nonneg hKE hsl); linarith
  have e3 : KE ≤ KE * b2 := by
    have := mul_le_mul_of_nonneg_left hb2 hKE; linarith
  have q1 : 0 ≤ KE * b2 * W := mul_nonneg (mul_nonneg hKE hb0) hW
  have q2 : 0 ≤ KE * b2 * T := mul_nonneg (mul_nonneg hKE hb0) hsl
  have q3 : 0 ≤ KE * b2 := mul_nonneg hKE hb0
  have q4 : 0 ≤ KB * T := mul_nonneg hKB hsl
  have q5 : 0 ≤ K7 * T := mul_nonneg hK7 hsl
  have q6 : 0 ≤ K7 * W := mul_nonneg hK7 hW
  have q7 : 0 ≤ KB * W := mul_nonneg hKB hW
  nlinarith

/-- The constant of the count of outer indices. -/
abbrev KO (B C : ℕ) : ℕ :=
  700 * (6 * c0 B + 8 * C + 8) * (max B 2) ^ 2 + 30 * (3 * c0 B + 5 * C + 8) + 20 * K7 B C

theorem outer_card_real {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) :
    ((outerSet x C B).card : ℝ) ≤ (2 : ℝ) ^ ((KO B C : ℝ) * ((x.Nfix : ℝ) / ellR x +
      Real.sqrt x.Nfix * x.lamR * Real.logb 2 ((x.Nfix : ℝ) + x.μ' + 2) + 1)) := by
  have h1 := outerSet_card (x := x) (C := C) B
  have h2 := candSet_pow hC h
  have h3 := AB_le hC h
  have hnat : (outerSet x C B).card ≤
      2 ^ (8 * E0 x B C * h0 x) * (2 ^ (ESub x B C * (J x * 4)) * Qp x ^ (K7 B C * CH x)) :=
    h1.trans (Nat.mul_le_mul h2 h3)
  have hLp : (0 : ℝ) < (Qp x : ℝ) := by unfold Qp; positivity
  have hQ : ((Qp x : ℕ) : ℝ) = (x.Nfix : ℝ) + x.μ' + 2 := by unfold Qp; push_cast; ring
  set L := LQ x
  have hQL : ((Qp x : ℕ) : ℝ) = (2 : ℝ) ^ L := by
    have : L = Real.logb 2 ((Qp x : ℕ) : ℝ) := by rw [hQ]
    rw [this, Real.rpow_logb (by norm_num) (by norm_num) hLp]
  have hreal : ((outerSet x C B).card : ℝ) ≤ (2 : ℝ) ^ (((8 * E0 x B C * h0 x : ℕ) : ℝ) +
      ((ESub x B C * (J x * 4) : ℕ) : ℝ) + L * ((K7 B C * CH x : ℕ) : ℝ)) := by
    have := (Nat.cast_le (α := ℝ)).2 hnat
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
      ← hQL, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    push_cast at this ⊢
    rw [mul_assoc]; exact this
  refine hreal.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  -- the exponent
  have hLL : (1 : ℝ) ≤ LL x := by exact_mod_cast LL_pos x
  have hL1 := LQ_ge_one (x := x)
  have hl : (1 : ℝ) ≤ x.lamR := by exact_mod_cast lam_pos x
  have hBe : (Be x : ℝ) = (LL x : ℝ) ^ 2 := by unfold Be; rw [ellR_eq]; push_cast; ring
  have hBe0 : (0 : ℝ) < Be x := by rw [hBe]; positivity
  have hh0 : (h0 x : ℝ) ≤ 8 * nV x / (LL x : ℝ) ^ 2 + 1 := by
    have := Nat.cast_div_le (α := ℝ) (m := 8 * nV x + Be x) (n := Be x)
    unfold h0
    refine this.trans (le_of_eq ?_)
    rw [← hBe]; push_cast; field_simp
  have hE0 : (E0 x B C : ℝ) ≤ (6 * c0 B + 8 * C + 8 : ℕ) * LL x := by
    have : E0 x B C ≤ (6 * c0 B + 8 * C + 8) * LL x := by
      unfold E0 GG; have := LL_pos x; nlinarith
    exact_mod_cast this
  have hES : (ESub x B C : ℝ) ≤ (3 * c0 B + 5 * C + 8 : ℕ) * LL x := by
    have : ESub x B C ≤ (3 * c0 B + 5 * C + 8) * LL x := by
      unfold ESub GG; have := LL_pos x; nlinarith
    exact_mod_cast this
  have hnV : (nV x : ℝ) ≤ ((max B 2) ^ 2 : ℕ) * 10 * ((x.Nfix : ℝ) + 1) := by
    have := nV_le x h; exact_mod_cast (by simpa [mul_comm, mul_assoc, mul_left_comm] using this)
  have hF1 := F1 (x := x)
  have hF2 := F2 (x := x)
  have hF3 := F3 (x := x)
  set KE : ℝ := ((6 * c0 B + 8 * C + 8 : ℕ) : ℝ)
  set KB : ℝ := ((3 * c0 B + 5 * C + 8 : ℕ) : ℝ)
  set b2 : ℝ := (((max B 2) ^ 2 : ℕ) : ℝ)
  set s := Real.sqrt (x.Nfix : ℝ)
  set lam : ℝ := (x.lamR : ℝ)
  set N : ℝ := (x.Nfix : ℝ)
  set l : ℝ := (LL x : ℝ)
  have hKE : 0 ≤ KE := Nat.cast_nonneg _
  have hKB : 0 ≤ KB := Nat.cast_nonneg _
  have hb2 : 1 ≤ b2 := by
    have : 1 ≤ (max B 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    simp only [b2]; exact Nat.one_le_cast.2 this
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hW : 0 ≤ N / l := by positivity
  -- term (a)
  have ta : ((8 * E0 x B C * h0 x : ℕ) : ℝ) ≤ 640 * KE * b2 * (N / l + 1) + 8 * KE * l := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hh0' : (h0 x : ℝ) ≤ 80 * b2 * (N + 1) / l ^ 2 + 1 := by
      refine hh0.trans ?_
      have : 8 * (nV x : ℝ) ≤ 80 * b2 * (N + 1) := by nlinarith
      gcongr ?_ / _ + _
    have hE0' : 0 ≤ (E0 x B C : ℝ) := Nat.cast_nonneg _
    have hh00 : 0 ≤ (h0 x : ℝ) := Nat.cast_nonneg _
    calc 8 * (E0 x B C : ℝ) * h0 x ≤ 8 * (KE * l) * (80 * b2 * (N + 1) / l ^ 2 + 1) := by
          gcongr
      _ = 640 * KE * b2 * (N / l + 1 / l) + 8 * KE * l := by field_simp; ring
      _ ≤ 640 * KE * b2 * (N / l + 1) + 8 * KE * l := by
          have : 1 / l ≤ 1 := by rw [div_le_one (by linarith)]; exact hLL
          gcongr
  -- term (b)
  have tb : ((ESub x B C * (J x * 4) : ℕ) : ℝ) ≤ 4 * KB * (4 * s * lam * L + 2) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hJ0 : (0 : ℝ) ≤ J x := Nat.cast_nonneg _
    calc (ESub x B C : ℝ) * (J x * 4) ≤ (KB * l) * (J x * 4) := by gcongr
      _ = 4 * KB * (J x * l) := by ring
      _ ≤ _ := by gcongr
  -- term (c)
  have tc : L * ((K7 B C * CH x : ℕ) : ℝ) ≤ (K7 B C : ℝ) * (20 * s * lam) * L := by
    push_cast
    have : (0 : ℝ) ≤ K7 B C := Nat.cast_nonneg _
    rw [show L * ((K7 B C : ℝ) * CH x) = (K7 B C : ℝ) * CH x * L by ring]
    gcongr
  have hKO : (KO B C : ℝ) = 700 * KE * b2 + 30 * KB + 20 * (K7 B C : ℝ) := by
    simp only [KE, KB, b2]; unfold KO; push_cast; ring
  rw [hKO]
  have hK7 : (0 : ℝ) ≤ K7 B C := Nat.cast_nonneg _
  have hsl : 0 ≤ s * lam * L := by positivity
  have hEl : Real.logb 2 (N + x.μ' + 2) = L := rfl
  rw [hEl]
  exact final_arith hKE hKB hK7 hb2 hW hsl hF1 ta tb tc

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.outer_card_real
