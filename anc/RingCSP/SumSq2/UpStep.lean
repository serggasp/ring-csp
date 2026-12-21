module

public import RingCSP.A3.PartLowerSharpSigma
public import RingCSP.SumSq2.SigmaUp
public import RingCSP.SumSq2.UpPoint
public import RingCSP.SumSq2.UpFinal

@[expose] public section

namespace RingCSP.SumSq2

open RingCSPSpecA3 RingCSP.A3

private lemma UpStep_c_sq : cHR ^ 2 = 2 * Real.pi ^ 2 / 3 := by
  unfold cHR; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

private lemma UpStep_c_bounds : 2 ≤ cHR ∧ cHR ≤ 3 := by
  have h := UpStep_c_sq
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  have hc0 : 0 ≤ cHR := by unfold cHR; positivity
  constructor <;> nlinarith

open ArithmeticFunction in
/-- The induction step for `f(m) = e^{c√m}/√(m+1)`, `n ≥ 10^6`:
`Σ_{k=1}^{n} σ(k) f(n−k) ≤ n f(n)`. -/
theorem up_step (n : ℕ) (hn : 10 ^ 6 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (sigma 1 k : ℝ) *
        (Real.exp (cHR * Real.sqrt ((n - k : ℕ) : ℝ)) / Real.sqrt (((n - k : ℕ) : ℝ) + 1)) ≤
      (n : ℝ) * (Real.exp (cHR * Real.sqrt n) / Real.sqrt ((n : ℝ) + 1)) := by
  obtain ⟨hc2, hc3⟩ := UpStep_c_bounds
  have hcsq := UpStep_c_sq
  set c := cHR with hc
  have hc0 : 0 < c := by linarith
  have hnr : (10 ^ 6 : ℝ) ≤ n := by exact_mod_cast hn
  set s := Real.sqrt (n : ℝ) with hs_def
  have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hsnn : 0 ≤ s := Real.sqrt_nonneg _
  have hs : 1000 ≤ s := by nlinarith
  have hs0 : 0 < s := by linarith
  set β := c / (2 * s) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (by positivity)]; linarith
  have hβi : β⁻¹ = 2 * s / c := by rw [hβ, inv_div]
  set q1 := 1 / (2 * (s ^ 2 + 1)) with hq1
  set q2 := 1 / (s ^ 2 + 1) ^ 2 - c / (8 * s ^ 3) with hq2
  set q4 := 3 * c ^ 2 / (256 * s ^ 6) with hq4
  set F := Real.exp (c * s) / Real.sqrt ((n : ℝ) + 1) with hF
  have hF0 : 0 ≤ F := by positivity
  have m0 := sharpS_summable 0 hβ0
  have m1 := sharpS_summable 1 hβ0
  have m2 := sharpS_summable 2 hβ0
  have m4 := sharpS_summable 4 hβ0
  have M1 := m0.add (m1.mul_left q1)
  have M2 := M1.add (m2.mul_left q2)
  set h : ℕ → ℝ := fun k => (sigma 1 k : ℝ) * (k : ℝ) ^ 0 * Real.exp (-(β * k)) +
    q1 * ((sigma 1 k : ℝ) * (k : ℝ) ^ 1 * Real.exp (-(β * k))) +
    q2 * ((sigma 1 k : ℝ) * (k : ℝ) ^ 2 * Real.exp (-(β * k))) +
    q4 * ((sigma 1 k : ℝ) * (k : ℝ) ^ 4 * Real.exp (-(β * k))) with hh
  have hhs : Summable h := M2.add (m4.mul_left q4)
  have htsum : ∑' k, h k = sharpS 0 β + q1 * sharpS 1 β + q2 * sharpS 2 β +
      q4 * sharpS 4 β := by
    simp only [sharpS]
    rw [hh, Summable.tsum_add M2 (m4.mul_left q4), Summable.tsum_add M1 (m2.mul_left q2),
      Summable.tsum_add m0 (m1.mul_left q1), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have hform : ∀ k : ℕ, h k = (sigma 1 k : ℝ) * Real.exp (-(c / (2 * s) * k)) *
      upQ s c k := by
    intro k; rw [hh]; unfold upQ; ring
  have hpi : Real.pi ^ 2 = 3 * c ^ 2 / 2 := by rw [hcsq]; ring
  have k0 : ∑' k, h k ≤ (n : ℝ) := by
    rw [htsum, ← hs2]
    apply up_final s c _ _ _ _ hs hc2 hc3
    · have := sq2S0_upper β hβ0
      have e0 : Real.pi ^ 2 / 6 * (β⁻¹) ^ 2 - 1 / 2 * β⁻¹ + 1 / 24 =
          s ^ 2 - s / c + 1 / 24 := by rw [hpi, hβi]; field_simp; ring
      linarith
    · have := sq2S1_upper β hβ0 hβ1
      have e0 : Real.pi ^ 2 / 3 * (β⁻¹) ^ 3 = 4 * s ^ 3 / c := by
        rw [hpi, hβi]; field_simp; ring
      linarith
    · have := sq2S2_lower β hβ0 hβ1
      have e0 : Real.pi ^ 2 * (β⁻¹) ^ 4 - 2 * (β⁻¹) ^ 3 =
          24 * s ^ 4 / c ^ 2 - 16 * s ^ 3 / c ^ 3 := by
        rw [hpi, hβi]; field_simp; ring
      linarith
    · have h4 := sharpS_high 4 hβ0
      have hb2 : 0 < β / 2 := by positivity
      have h0u := sharpS0_upper (β / 2) hb2
      have hb2i : (β / 2)⁻¹ = 4 * s / c := by rw [hβ]; field_simp; ring
      have e0 : Real.pi ^ 2 / 6 * ((β / 2)⁻¹) ^ 2 + 1 / 24 = 4 * s ^ 2 + 1 / 24 := by
        rw [hpi, hb2i]; field_simp; ring
      have hf : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hf, hβi] at h4
      have h2s : 2 * (2 * s / c) = 4 * s / c := by ring
      rw [h2s] at h4
      have := mul_le_mul_of_nonneg_left (h0u.trans e0.le)
        (by positivity : (0 : ℝ) ≤ 24 * (4 * s / c) ^ 4)
      linarith
  have hnn : ∀ k : ℕ, 0 ≤ h k := by
    intro k
    rw [hform]
    exact mul_nonneg (by positivity) (upQ_pos s c k hs0 (by positivity)).le
  have k1 : ∑ k ∈ Finset.Icc 1 n, h k ≤ ∑' k, h k :=
    hhs.sum_le_tsum _ (fun k _ => hnn k)
  have k3 : ∀ k ∈ Finset.Icc 1 n, (sigma 1 k : ℝ) *
      (Real.exp (c * Real.sqrt ((n - k : ℕ) : ℝ)) / Real.sqrt (((n - k : ℕ) : ℝ) + 1)) ≤
        F * h k := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [Nat.cast_sub hkn, hform, hF]
    exact up_point n s c _ k hs hs2 hc2 hc3 (by positivity) (by positivity)
      (by exact_mod_cast hkn)
  calc _ ≤ ∑ k ∈ Finset.Icc 1 n, F * h k := Finset.sum_le_sum k3
    _ = F * ∑ k ∈ Finset.Icc 1 n, h k := by rw [Finset.mul_sum]
    _ ≤ F * (n : ℝ) := mul_le_mul_of_nonneg_left (k1.trans k0) hF0
    _ = _ := by rw [mul_comm]

end RingCSP.SumSq2
