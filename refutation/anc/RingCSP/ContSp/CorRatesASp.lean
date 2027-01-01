module

public import RingCSP.ContSp.RARuns
public import RingCSP.ContSp.RARate
public import RingCSP.ContSp.RAPolyT
public import RingCSP.ContSp.RABridge
public import RingCSP.RA.CorRatesA
public import RingCSP.Unif.UKC1

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSP.Cont RingCSP.Front RingCSP.Main RingCSP.Unif Groundwork

/-- F6 time/space arithmetic in `ℕ`. -/
private theorem F6_nat (C D e X L t Sz Λ : ℕ) (hX : 1 ≤ X) (hΛ : Λ ≤ 2 * X)
    (ht : t ≤ (Λ * (L + 1)) ^ e) (hS : Sz ≤ (L + 1) ^ e) :
    C * ((t + 1) * (L + Sz + 1)) ^ D ≤
        C * 4 ^ D * 2 ^ ((e + 1) * D) * X ^ ((e + 1) * D) * (L + 1) ^ (2 * ((e + 1) * D)) ∧
      C * (L + Sz + 1) ^ D ≤ C * 2 ^ D * (L + 1) ^ (2 * ((e + 1) * D)) := by
  have hY : 1 ≤ L + 1 := by omega
  have h2XY : 1 ≤ 2 * X * (L + 1) := by nlinarith
  have hYe : (L + 1) ^ e ≤ (L + 1) ^ (e + 1) := Nat.pow_le_pow_right hY (by omega)
  have hY1 : L + 1 ≤ (L + 1) ^ (e + 1) := Nat.le_self_pow (by omega) _
  have hsp : L + Sz + 1 ≤ 2 * (L + 1) ^ (e + 1) := by omega
  have ht1 : t ≤ (2 * X * (L + 1)) ^ (e + 1) :=
    ht.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hΛ) e).trans
      (Nat.pow_le_pow_right h2XY (by omega)))
  have h1 : 1 ≤ (2 * X * (L + 1)) ^ (e + 1) := Nat.one_le_pow _ _ h2XY
  have htt : t + 1 ≤ 2 * (2 * X * (L + 1)) ^ (e + 1) := by omega
  have hprod : (t + 1) * (L + Sz + 1) ≤
      4 * (2 * X) ^ (e + 1) * (L + 1) ^ (2 * (e + 1)) := by
    calc (t + 1) * (L + Sz + 1) ≤ (2 * (2 * X * (L + 1)) ^ (e + 1)) * (2 * (L + 1) ^ (e + 1)) :=
          Nat.mul_le_mul htt hsp
      _ = 4 * (2 * X) ^ (e + 1) * (L + 1) ^ (2 * (e + 1)) := by
          rw [mul_pow (2 * X), show 2 * (e + 1) = (e + 1) + (e + 1) by ring, pow_add]; ring
  have hE : 1 ≤ (L + 1) ^ (e + 1) := Nat.one_le_pow _ _ hY
  constructor
  · calc C * ((t + 1) * (L + Sz + 1)) ^ D
        ≤ C * (4 * (2 * X) ^ (e + 1) * (L + 1) ^ (2 * (e + 1))) ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod D)
      _ = C * 4 ^ D * 2 ^ ((e + 1) * D) * X ^ ((e + 1) * D) * (L + 1) ^ (2 * ((e + 1) * D)) := by
          simp only [mul_pow, ← pow_mul, ← mul_assoc 2 (e + 1) D]
          ring
  · calc C * (L + Sz + 1) ^ D ≤ C * (2 * (L + 1) ^ (e + 1)) ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsp D)
      _ = C * 2 ^ D * (L + 1) ^ ((e + 1) * D) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ C * 2 ^ D * (L + 1) ^ (2 * ((e + 1) * D)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY (by omega))

/-- F6 rate arithmetic: `⌈2^r⌉^N ≤ 2^N ⌈2^{(N+1) r}⌉` for `r ≥ 0`. -/
private theorem F6_ceil (N : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ⌈(2 : ℝ) ^ r⌉₊ ^ N ≤ 2 ^ N * ⌈(2 : ℝ) ^ ((N + 1 : ℝ) * r)⌉₊ := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := Real.one_le_rpow (by norm_num) hr
  have hc : (⌈(2 : ℝ) ^ r⌉₊ : ℝ) ≤ 2 * (2 : ℝ) ^ r := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ r)
    linarith
  have hpow : (2 : ℝ) ^ ((N + 1 : ℝ) * r) = ((2 : ℝ) ^ r) ^ (N + 1) := by
    rw [mul_comm, Real.rpow_mul (by norm_num)]
    norm_cast
  have key : ((⌈(2 : ℝ) ^ r⌉₊ ^ N : ℕ) : ℝ) ≤ ((2 ^ N * ⌈(2 : ℝ) ^ ((N + 1 : ℝ) * r)⌉₊ : ℕ) : ℝ) := by
    push_cast
    calc (⌈(2 : ℝ) ^ r⌉₊ : ℝ) ^ N ≤ (2 * (2 : ℝ) ^ r) ^ N :=
          pow_le_pow_left₀ (by positivity) hc N
      _ = 2 ^ N * ((2 : ℝ) ^ r) ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * ((2 : ℝ) ^ r) ^ (N + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (by positivity)
      _ ≤ 2 ^ N * (⌈(2 : ℝ) ^ ((N + 1 : ℝ) * r)⌉₊ : ℝ) := by
          rw [← hpow]
          exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  exact_mod_cast key

/-- **F6.** `cor:rates`(a) in polynomial space. -/
theorem cor_rates_a_space : CorRatesASpace := by
  obtain ⟨c1, hc1⟩ := exists_C1OK
  obtain ⟨cp, htab⟩ := polyT_tab c1
  obtain ⟨x0, hx0, c, hc, e, hruns⟩ := raSM_runs c1 hc1 cp
  obtain ⟨hP⟩ := raSM_isPolyT c1 cp x0 hx0 htab
  have hPi : IsPolyT (RingCSP.ContSp.raSM c1 cp x0) := hP
  obtain ⟨Γ, i1, i2, i3, i4, TM, out, C, D, hinj, hTM⟩ :=
    stepped_countsTS (RingCSP.ContSp.raSM c1 cp x0)
  set N := (e + 1) * D with hN
  refine ⟨c * ((N : ℝ) + 1), 2 * N, by positivity, fun k hk => ?_⟩
  refine ⟨Γ, i1, i2, i3, i4, TM, out, C * 4 ^ D * 4 ^ N + C * 2 ^ D, hinj, fun F hF => ?_⟩
  obtain ⟨t, Sz, ht, hSz, hrun⟩ := hruns F
  set r : ℝ := c * k * F.length / Real.sqrt (Real.logb 2 (2 + F.length)) with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  set X := ⌈(2 : ℝ) ^ r⌉₊ with hX
  have hX1 : 1 ≤ X := by
    rw [hX, Nat.one_le_ceil_iff]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hΛ : engLam c RingCSP.ContSp.raEv (raBF F) ≤ 2 * X := by
    have h1 := raLam_le c hc k (by omega) F hF
    have h2 : (2 : ℝ) ^ r ≤ X := Nat.le_ceil _
    have h3 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have : (engLam c RingCSP.ContSp.raEv (raBF F) : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by
      push_cast; rw [← hr] at h1; linarith
    exact_mod_cast this
  obtain ⟨hT, hS⟩ := F6_nat C D e X (encLen F) t Sz _ hX1 hΛ ht hSz
  have hceil := F6_ceil N r hr0
  have hexp : c * ((N : ℝ) + 1) * k * F.length / Real.sqrt (Real.logb 2 (2 + F.length)) =
      ((N : ℝ) + 1) * r := by rw [hr]; ring
  have hL : encLen F + 1 ≤ 8 * encLen F + 1 := by omega
  refine RingCSP.Space2.OutputsWithinTimeSpace.mono (hTM F t Sz hrun) ?_ ?_
  · unfold RingCSPSpecRatesA.ratesABound
    rw [RingCSP.Main.length_encodingOver, hexp]
    rw [← hN] at hT
    have h4 : (4 : ℕ) ^ N = 2 ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
    calc _ ≤ C * 4 ^ D * 2 ^ N * X ^ N * (encLen F + 1) ^ (2 * N) := hT
      _ ≤ C * 4 ^ D * 2 ^ N * (2 ^ N * ⌈(2 : ℝ) ^ (((N : ℝ) + 1) * r)⌉₊) *
            (encLen F + 1) ^ (2 * N) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hceil)
      _ = C * 4 ^ D * 4 ^ N * ⌈(2 : ℝ) ^ (((N : ℝ) + 1) * r)⌉₊ * (encLen F + 1) ^ (2 * N) := by
          rw [h4]; ring
      _ ≤ (C * 4 ^ D * 4 ^ N + C * 2 ^ D) * ⌈(2 : ℝ) ^ (((N : ℝ) + 1) * r)⌉₊ *
            (8 * encLen F + 1) ^ (2 * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
            (Nat.pow_le_pow_left hL _)
  · unfold inSpace
    beta_reduce
    rw [RingCSP.Main.length_encodingOver]
    calc _ ≤ C * 2 ^ D * (encLen F + 1) ^ (2 * N) := hS
      _ ≤ (C * 4 ^ D * 4 ^ N + C * 2 ^ D) * (8 * encLen F + 1) ^ (2 * N) :=
          Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_left hL _)

end RingCSP.ContSp
