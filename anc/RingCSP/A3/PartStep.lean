module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.SigmaSums
public import RingCSP.A3.SqrtTaylor

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

private lemma ps_c_sq : cHR ^ 2 = 2 * Real.pi ^ 2 / 3 := by
  unfold cHR; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

private lemma ps_c_bounds : 2 ≤ cHR ∧ cHR ≤ 3 := by
  have h := ps_c_sq
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  have hc0 : 0 ≤ cHR := by unfold cHR; positivity
  constructor <;> nlinarith

/-- The final numerical inequality. -/
private lemma ps_final (s c S0 S1 S2 S3 : ℝ) (hs : 1581 ≤ s) (hc2 : 2 ≤ c) (hc3 : c ≤ 3)
    (h0 : s ^ 2 - s / c - 1 ≤ S0) (h1 : 4 * s ^ 3 / c - 2 * s ^ 2 / c ^ 2 - 2 * s / c ≤ S1)
    (h2 : S2 ≤ 24 * s ^ 4 / c ^ 2) (h3 : S3 ≤ 192 * s ^ 5 / c ^ 3) :
    s ^ 2 ≤ S0 + 2 / (s ^ 2 + 2) * S1 - c / (8 * s ^ 3) * S2 -
      (c / (2 * s ^ 5) + 24 / s ^ 6) * S3 := by
  have hs0 : 0 < s := by linarith
  have hc0 : 0 < c := by linarith
  set v := s / c with hv
  have hvc : v * c = s := by rw [hv]; field_simp
  have hv0 : 0 < v := by positivity
  have hv2 : v ≤ s / 2 := by rw [hv]; exact div_le_div_of_nonneg_left hs0.le (by norm_num) hc2
  have hv3 : s / 3 ≤ v := by rw [hv]; exact div_le_div_of_nonneg_left hs0.le hc0 hc3
  -- (a)
  have ta : c / (8 * s ^ 3) * S2 ≤ 3 * v := by
    calc c / (8 * s ^ 3) * S2 ≤ c / (8 * s ^ 3) * (24 * s ^ 4 / c ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 3 * v := by rw [hv]; field_simp; ring
  -- (b)
  have tb : (c / (2 * s ^ 5) + 24 / s ^ 6) * S3 ≤ 25 := by
    calc (c / (2 * s ^ 5) + 24 / s ^ 6) * S3 ≤ (c / (2 * s ^ 5) + 24 / s ^ 6) * (192 * s ^ 5 / c ^ 3) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 96 / c ^ 2 + 4608 / (s * c ^ 3) := by field_simp; ring
      _ ≤ 24 + 1 := by
          gcongr
          · rw [div_le_iff₀ (by positivity)]; nlinarith
          · rw [div_le_iff₀ (by positivity)]
            have : (8 : ℝ) ≤ c ^ 3 := by nlinarith
            nlinarith
      _ = 25 := by norm_num
  -- (c)
  have tc : 8 * v - 3 ≤ 2 / (s ^ 2 + 2) * S1 := by
    have hL : 4 * s ^ 3 / c - 2 * s ^ 2 / c ^ 2 - 2 * s / c = 4 * s ^ 2 * v - 2 * v ^ 2 - 2 * v := by
      rw [hv]; field_simp
    rw [hL] at h1
    calc 8 * v - 3 ≤ 2 / (s ^ 2 + 2) * (4 * s ^ 2 * v - 2 * v ^ 2 - 2 * v) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ 2 / (s ^ 2 + 2) * S1 := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h0' : s ^ 2 - v - 1 ≤ S0 := by rw [hv]; exact h0
  nlinarith

/-- `1 + q k − A k² − C₃ k³ ≤ 0` once `2k > s²`. -/
private lemma ps_neg (s c k : ℝ) (hs : 1 ≤ s) (hc : 0 < c) (hk : s ^ 2 < 2 * k) :
    1 + 2 / (s ^ 2 + 2) * k - c / (8 * s ^ 3) * k ^ 2 - (c / (2 * s ^ 5) + 24 / s ^ 6) * k ^ 3
      ≤ 0 := by
  have hs0 : 0 < s := by linarith
  have hk0 : 0 < k := by nlinarith
  set r := k / s ^ 2 with hr
  have hr2 : 1 / 2 < r := by rw [hr, lt_div_iff₀ (by positivity)]; linarith
  have e1 : 24 / s ^ 6 * k ^ 3 = 24 * r ^ 3 := by rw [hr]; field_simp
  have e2 : 2 / (s ^ 2 + 2) * k ≤ 2 * r := by
    rw [hr, div_mul_eq_mul_div, mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hA : 0 ≤ c / (8 * s ^ 3) * k ^ 2 := by positivity
  have hB : 0 ≤ c / (2 * s ^ 5) * k ^ 3 := by positivity
  have : 1 + 2 * r ≤ 24 * r ^ 3 := by
    have hr0 : 0 < r := by linarith
    have hsq : 1 / 4 < r ^ 2 := by nlinarith
    have := mul_lt_mul_of_pos_left hsq hr0
    nlinarith
  nlinarith

/-- The pointwise lower bound for `2k ≤ n`. -/
private lemma ps_point (n s c σ k : ℝ) (hs : 1 ≤ s) (hsn : s ^ 2 = n) (hc : 0 < c) (hσ : 0 ≤ σ)
    (hk0 : 0 ≤ k) (hk : 2 * k ≤ n) :
    Real.exp (c * s) / (n + 2) ^ 2 * (σ * Real.exp (-(c / (2 * s) * k)) *
      (1 + 2 / (s ^ 2 + 2) * k - c / (8 * s ^ 3) * k ^ 2 - (c / (2 * s ^ 5) + 24 / s ^ 6) * k ^ 3))
      ≤ σ * (Real.exp (c * Real.sqrt (n - k)) / (n - k + 2) ^ 2) := by
  have hs0 : 0 < s := by linarith
  have hn0 : 0 < n := by rw [← hsn]; positivity
  have hsq : Real.sqrt n = s := by rw [← hsn, Real.sqrt_sq hs0.le]
  have h1 := sqrt_sub_ge n k hn0 hk0 hk
  rw [hsq, ← hsn] at h1
  set D := c / (8 * s ^ 3) * k ^ 2 + c / (8 * s ^ 5) * k ^ 3 with hD
  have hD0 : 0 ≤ D := by positivity
  have e1 : c * s - c / (2 * s) * k - D ≤ c * Real.sqrt (n - k) := by
    have := mul_le_mul_of_nonneg_left h1 hc.le
    rw [← hsn]
    have eq : c * (s - k / (2 * s) - k ^ 2 / (8 * s ^ 2 * s) - k ^ 3 / (8 * (s ^ 2) ^ 2 * s)) =
        c * s - c / (2 * s) * k - D := by rw [hD]; field_simp; ring
    linarith
  have e2 : Real.exp (c * s) * Real.exp (-(c / (2 * s) * k)) * Real.exp (-D) ≤
      Real.exp (c * Real.sqrt (n - k)) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have e3 : 1 - D ≤ Real.exp (-D) := by linarith [Real.add_one_le_exp (-D)]
  have hkn : k ≤ n := by linarith
  have e4 := ratio_sq_ge n k hn0.le hk0 hkn
  set R := ((n + 2) / (n - k + 2)) ^ 2 with hR
  set q := 2 * k / (n + 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one (by linarith)]; linarith
  have hq2 : q ≤ 2 * k / s ^ 2 := by
    rw [hq, hsn]; exact div_le_div_of_nonneg_left (by linarith) hn0 (by linarith)
  -- e^{-D} R ≥ 1 + q - D(1+q)
  have hP : 1 + q - D * (1 + q) ≤ Real.exp (-D) * R := by
    have hEpos := Real.exp_pos (-D)
    by_cases hD1 : D ≤ 1
    · have : (1 - D) * (1 + q) ≤ (1 - D) * R := mul_le_mul_of_nonneg_left e4 (by linarith)
      have : (1 - D) * R ≤ Real.exp (-D) * R := mul_le_mul_of_nonneg_right e3 (by positivity)
      nlinarith
    · have : 0 ≤ Real.exp (-D) * R := by positivity
      nlinarith
  have hbr : 1 + 2 / (s ^ 2 + 2) * k - c / (8 * s ^ 3) * k ^ 2 -
      (c / (2 * s ^ 5) + 24 / s ^ 6) * k ^ 3 ≤ 1 + q - D * (1 + q) := by
    have eqq : 2 / (s ^ 2 + 2) * k = q := by rw [hq, hsn]; ring
    have hAq : c / (8 * s ^ 3) * k ^ 2 * q ≤ c / (4 * s ^ 5) * k ^ 3 := by
      calc c / (8 * s ^ 3) * k ^ 2 * q ≤ c / (8 * s ^ 3) * k ^ 2 * (2 * k / s ^ 2) :=
            mul_le_mul_of_nonneg_left hq2 (by positivity)
        _ = c / (4 * s ^ 5) * k ^ 3 := by field_simp; ring
    have hBq : c / (8 * s ^ 5) * k ^ 3 * q ≤ c / (8 * s ^ 5) * k ^ 3 :=
      mul_le_of_le_one_right (by positivity) hq1
    have e5 : c / (2 * s ^ 5) * k ^ 3 = c / (4 * s ^ 5) * k ^ 3 + 2 * (c / (8 * s ^ 5) * k ^ 3) := by
      field_simp; ring
    have h24 : 0 ≤ 24 / s ^ 6 * k ^ 3 := by positivity
    rw [eqq, hD]
    nlinarith
  have hfac : 0 ≤ Real.exp (c * s) / (n + 2) ^ 2 * (σ * Real.exp (-(c / (2 * s) * k))) := by
    positivity
  have hden : 0 < n - k + 2 := by linarith
  calc Real.exp (c * s) / (n + 2) ^ 2 * (σ * Real.exp (-(c / (2 * s) * k)) *
        (1 + 2 / (s ^ 2 + 2) * k - c / (8 * s ^ 3) * k ^ 2 - (c / (2 * s ^ 5) + 24 / s ^ 6) * k ^ 3))
      = Real.exp (c * s) / (n + 2) ^ 2 * (σ * Real.exp (-(c / (2 * s) * k))) *
        (1 + 2 / (s ^ 2 + 2) * k - c / (8 * s ^ 3) * k ^ 2 - (c / (2 * s ^ 5) + 24 / s ^ 6) * k ^ 3) := by
        ring
    _ ≤ Real.exp (c * s) / (n + 2) ^ 2 * (σ * Real.exp (-(c / (2 * s) * k))) *
        (Real.exp (-D) * R) := mul_le_mul_of_nonneg_left (hbr.trans hP) hfac
    _ = σ * (Real.exp (c * s) * Real.exp (-(c / (2 * s) * k)) * Real.exp (-D) / (n - k + 2) ^ 2) := by
        rw [hR]; field_simp
    _ ≤ σ * (Real.exp (c * Real.sqrt (n - k)) / (n - k + 2) ^ 2) := by
        gcongr

open ArithmeticFunction in
theorem part_step (n : ℕ) (hn : 2500000 ≤ n) :
    (n : ℝ) * (Real.exp (cHR * Real.sqrt n) / ((n : ℝ) + 2) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 n, (sigma 1 k : ℝ) *
        (Real.exp (cHR * Real.sqrt ((n - k : ℕ) : ℝ)) / (((n - k : ℕ) : ℝ) + 2) ^ 2) := by
  obtain ⟨hc2, hc3⟩ := ps_c_bounds
  have hcsq := ps_c_sq
  set c := cHR with hc
  have hc0 : 0 < c := by linarith
  have hnr : (2500000 : ℝ) ≤ n := by exact_mod_cast hn
  set s := Real.sqrt (n : ℝ) with hs_def
  have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hsnn : 0 ≤ s := Real.sqrt_nonneg _
  have hs : 1581 ≤ s := by nlinarith
  have hs0 : 0 < s := by linarith
  set β := c / (2 * s) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (by positivity)]; linarith
  set q := 2 / (s ^ 2 + 2) with hq
  set A := c / (8 * s ^ 3) with hA
  set C3 := c / (2 * s ^ 5) + 24 / s ^ 6 with hC3
  set F := Real.exp (c * s) / ((n : ℝ) + 2) ^ 2 with hF
  have hF0 : 0 ≤ F := by positivity
  obtain ⟨m0, l0⟩ := sigma_sum0_lower β hβ0 hβ1
  obtain ⟨m1, l1⟩ := sigma_sum1_lower β hβ0 hβ1
  obtain ⟨m2, l2⟩ := sigma_sum2_upper β hβ0 hβ1
  obtain ⟨m3, l3⟩ := sigma_sum3_upper β hβ0 hβ1
  set S0 := ∑' k : ℕ, (sigma 1 k : ℝ) * Real.exp (-(β * k))
  set S1 := ∑' k : ℕ, (sigma 1 k : ℝ) * k * Real.exp (-(β * k))
  set S2 := ∑' k : ℕ, (sigma 1 k : ℝ) * k ^ 2 * Real.exp (-(β * k))
  set S3 := ∑' k : ℕ, (sigma 1 k : ℝ) * k ^ 3 * Real.exp (-(β * k))
  set h : ℕ → ℝ := fun k => (sigma 1 k : ℝ) * Real.exp (-(β * k)) +
    q * ((sigma 1 k : ℝ) * k * Real.exp (-(β * k))) -
    A * ((sigma 1 k : ℝ) * k ^ 2 * Real.exp (-(β * k))) -
    C3 * ((sigma 1 k : ℝ) * k ^ 3 * Real.exp (-(β * k))) with hh
  have hhs : Summable h :=
    ((m0.add (m1.mul_left q)).sub (m2.mul_left A)).sub (m3.mul_left C3)
  have htsum : ∑' k, h k = S0 + q * S1 - A * S2 - C3 * S3 := by
    rw [hh, Summable.tsum_sub ((m0.add (m1.mul_left q)).sub (m2.mul_left A)) (m3.mul_left C3),
      Summable.tsum_sub (m0.add (m1.mul_left q)) (m2.mul_left A),
      Summable.tsum_add m0 (m1.mul_left q), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have hform : ∀ k : ℕ, h k = (sigma 1 k : ℝ) * Real.exp (-(c / (2 * s) * k)) *
      (1 + 2 / (s ^ 2 + 2) * k - c / (8 * s ^ 3) * k ^ 2 -
        (c / (2 * s ^ 5) + 24 / s ^ 6) * (k : ℝ) ^ 3) := by
    intro k; rw [hh]; ring
  have hpi : Real.pi ^ 2 = 3 * c ^ 2 / 2 := by rw [hcsq]; ring
  have k0 : (n : ℝ) ≤ ∑' k, h k := by
    rw [htsum, ← hs2]
    apply ps_final s c S0 S1 S2 S3 hs hc2 hc3
    · have : Real.pi ^ 2 / (6 * β ^ 2) - 1 / (2 * β) - 1 = s ^ 2 - s / c - 1 := by
        rw [hpi, hβ]; field_simp; ring
      linarith
    · have : Real.pi ^ 2 / (3 * β ^ 3) - 1 / (2 * β ^ 2) - 1 / β =
          4 * s ^ 3 / c - 2 * s ^ 2 / c ^ 2 - 2 * s / c := by
        rw [hpi, hβ]; field_simp; ring
      linarith
    · have : Real.pi ^ 2 / β ^ 4 = 24 * s ^ 4 / c ^ 2 := by rw [hpi, hβ]; field_simp; ring
      linarith
    · have : 4 * Real.pi ^ 2 / β ^ 5 = 192 * s ^ 5 / c ^ 3 := by rw [hpi, hβ]; field_simp; ring
      linarith
  have hneg : ∀ k : ℕ, n < 2 * k → h k ≤ 0 := by
    intro k hk
    rw [hform]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply ps_neg s c k (by linarith) hc0
    rw [hs2]; exact_mod_cast hk
  have k1 : ∑' k, h k ≤ ∑ k ∈ Finset.range (n + 1), h k := by
    rw [← hhs.sum_add_tsum_nat_add (n + 1)]
    have : ∑' i : ℕ, h (i + (n + 1)) ≤ 0 := tsum_nonpos fun i => hneg _ (by omega)
    linarith
  have k2 : ∑ k ∈ Finset.range (n + 1), h k = ∑ k ∈ Finset.Icc 1 n, h k := by
    symm
    apply Finset.sum_subset
    · intro x hx; simp only [Finset.mem_Icc] at hx; simp only [Finset.mem_range]; omega
    · intro x hxr hx
      have : x = 0 := by
        simp only [Finset.mem_range] at hxr
        simp only [Finset.mem_Icc, not_and_or] at hx; omega
      subst this; simp [hh]
  have k3 : ∀ k ∈ Finset.Icc 1 n, F * h k ≤ (sigma 1 k : ℝ) *
      (Real.exp (c * Real.sqrt ((n - k : ℕ) : ℝ)) / (((n - k : ℕ) : ℝ) + 2) ^ 2) := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [Nat.cast_sub hkn]
    by_cases h2k : 2 * k ≤ n
    · rw [hform, hF]
      exact ps_point n s c _ k (by linarith) hs2 hc0 (by positivity) (by positivity)
        (by exact_mod_cast h2k)
    · have : h k ≤ 0 := hneg k (by omega)
      have h1 : F * h k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hF0 this
      have hkr : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have : 0 ≤ (sigma 1 k : ℝ) *
          (Real.exp (c * Real.sqrt ((n : ℝ) - k)) / ((n : ℝ) - k + 2) ^ 2) := by
        apply mul_nonneg (by positivity)
        apply div_nonneg (Real.exp_pos _).le (sq_nonneg _)
      linarith
  calc (n : ℝ) * F ≤ (∑' k, h k) * F := mul_le_mul_of_nonneg_right k0 hF0
    _ ≤ (∑ k ∈ Finset.Icc 1 n, h k) * F := by rw [← k2]; exact mul_le_mul_of_nonneg_right k1 hF0
    _ = ∑ k ∈ Finset.Icc 1 n, F * h k := by rw [Finset.sum_mul]; simp only [mul_comm]
    _ ≤ _ := Finset.sum_le_sum k3

end RingCSP.A3
