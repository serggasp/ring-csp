module

public import RingCSP.A3.PartLowerSharpSigma
public import RingCSP.SumSq2.SigmaUp
public import RingCSP.SumSq2.UpPoint
public import RingCSP.SumSq3.PhiPoint
public import RingCSP.SumSq3.GeomPow
public import RingCSP.SumSq3.StepFinal

@[expose] public section

namespace RingCSP.SumSq3

open RingCSPSpecA3 RingCSP.A3 RingCSP.SumSq2

private lemma Step3_c_sq : cHR ^ 2 = 2 * Real.pi ^ 2 / 3 := by
  unfold cHR; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

private lemma Step3_c_bounds : 2 ≤ cHR ∧ cHR ≤ 3 := by
  have h := Step3_c_sq
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  have hc0 : 0 ≤ cHR := by unfold cHR; positivity
  constructor <;> nlinarith

/-- `Σ_{k ∈ [1, n]} k^j e^{−bk} ≤ j! ((1+b)/b)^{j+1}`. -/
private lemma Step3_T_le (b : ℝ) (hb : 0 < b) (j n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ j * Real.exp (-(b * k)) ≤
      (j.factorial : ℝ) * ((1 + b) / b) ^ (j + 1) := by
  refine le_trans ?_ (geom_pow_le b hb j (n + 1))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range]; omega
  · intro k _ _; positivity

set_option maxHeartbeats 800000 in
open ArithmeticFunction in
/-- The induction step for the partial sums, `n ≥ 10⁶`:
`Σ_{k=1}^{n} (σ(k) + 1) g(n−k) ≤ n g(n)`, `g = gS`. -/
theorem step3 (n : ℕ) (hn : 10 ^ 6 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, ((sigma 1 k : ℝ) + 1) * gS ((n - k : ℕ) : ℝ) ≤ (n : ℝ) * gS n := by
  obtain ⟨hc2, hc3⟩ := Step3_c_bounds
  have hcsq := Step3_c_sq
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
  have hβi : β⁻¹ = 2 * s / c := by rw [hβ, inv_div]
  set b := c / (2 * s) + 64 / s ^ 3 with hb
  have hδ : 0 < 64 / s ^ 3 := by positivity
  have hb0 : 0 < b := by positivity
  have hβb : β ≤ b := by rw [hb]; linarith
  have hδ1 : 64 / s ^ 3 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1000 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs 3
    linarith
  have hβ1' : β ≤ 1 / 2 := by
    rw [hβ, div_le_iff₀ (by positivity)]; linarith
  have hb1 : b ≤ 1 := by linarith
  have hbi : b⁻¹ ≤ 2 * s / c := by rw [← hβi]; exact inv_anti₀ hβ0 hβb
  have hbi0 : 0 < b⁻¹ := inv_pos.mpr hb0
  set q1 := 1 / (2 * (s ^ 2 + 1)) with hq1
  set q2 := 1 / (s ^ 2 + 1) ^ 2 - c / (8 * s ^ 3) with hq2
  set q4 := 3 * c ^ 2 / (256 * s ^ 6) with hq4
  have hq1nn : 0 ≤ q1 := by positivity
  have hq4nn : 0 ≤ q4 := by positivity
  have hq2np : q2 ≤ 0 := by
    rw [hq2, sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (s ^ 2) ^ 2 ≤ (s ^ 2 + 1) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity); linarith
    have h2 : 8 * s ^ 3 ≤ 2 * (s ^ 2) ^ 2 := by
      have : 8 * s ^ 3 ≤ s * s ^ 3 := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    nlinarith
  set F := Real.exp (c * s) / Real.sqrt ((n : ℝ) + 1) with hF
  have hF0 : 0 ≤ F := by positivity
  have hG : gS (n : ℝ) = F * phiS (n : ℝ) := by rw [gS, hF]
  have hphin : 0 ≤ phiS (n : ℝ) := le_trans (by norm_num) (phiS_ge _ (by positivity))
  set G := gS (n : ℝ) with hGdef
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  -- σ-part
  have m0 := sharpS_summable 0 hb0
  have m1 := sharpS_summable 1 hb0
  have m2 := sharpS_summable 2 hb0
  have m4 := sharpS_summable 4 hb0
  have M1 := m0.add (m1.mul_left q1)
  have M2 := M1.add (m2.mul_left q2)
  set h : ℕ → ℝ := fun k => (sigma 1 k : ℝ) * (k : ℝ) ^ 0 * Real.exp (-(b * k)) +
    q1 * ((sigma 1 k : ℝ) * (k : ℝ) ^ 1 * Real.exp (-(b * k))) +
    q2 * ((sigma 1 k : ℝ) * (k : ℝ) ^ 2 * Real.exp (-(b * k))) +
    q4 * ((sigma 1 k : ℝ) * (k : ℝ) ^ 4 * Real.exp (-(b * k))) with hh
  have hhs : Summable h := M2.add (m4.mul_left q4)
  have htsum : ∑' k, h k = sharpS 0 b + q1 * sharpS 1 b + q2 * sharpS 2 b +
      q4 * sharpS 4 b := by
    simp only [sharpS]
    rw [hh, Summable.tsum_add M2 (m4.mul_left q4), Summable.tsum_add M1 (m2.mul_left q2),
      Summable.tsum_add m0 (m1.mul_left q1), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have hform : ∀ k : ℕ, h k = (sigma 1 k : ℝ) * Real.exp (-(b * k)) * upQ s c k := by
    intro k; rw [hh]; unfold upQ; ring
  have hnn : ∀ k : ℕ, 0 ≤ h k := by
    intro k
    rw [hform]
    exact mul_nonneg (by positivity) (upQ_pos s c k hs0 (by positivity)).le
  have k1 : ∑ k ∈ Finset.Icc 1 n, h k ≤ ∑' k, h k :=
    hhs.sum_le_tsum _ (fun k _ => hnn k)
  -- 1-part
  set t : ℕ → ℝ := fun k => (k : ℝ) ^ 0 * Real.exp (-(b * k)) +
    q1 * ((k : ℝ) ^ 1 * Real.exp (-(b * k))) + q4 * ((k : ℝ) ^ 4 * Real.exp (-(b * k)))
    with ht
  set T0 := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 0 * Real.exp (-(b * k)) with hT0
  set T1 := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 1 * Real.exp (-(b * k)) with hT1
  set T4 := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4 * Real.exp (-(b * k)) with hT4
  have htsum' : ∑ k ∈ Finset.Icc 1 n, t k = T0 + q1 * T1 + q4 * T4 := by
    rw [ht, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have hupt : ∀ k : ℕ, Real.exp (-(b * k)) * upQ s c k ≤ t k := by
    intro k
    have hneg : q2 * (k : ℝ) ^ 2 * Real.exp (-(b * k)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hq2np (by positivity))
        (by positivity)
    have e : Real.exp (-(b * k)) * upQ s c k =
        t k + q2 * (k : ℝ) ^ 2 * Real.exp (-(b * k)) := by
      rw [ht]; unfold upQ; ring
    linarith
  -- final inequality
  have k0 : ∑' k, h k + (T0 + q1 * T1 + q4 * T4) ≤ (n : ℝ) := by
    rw [htsum, ← hs2]
    have hpi : Real.pi ^ 2 = 3 * c ^ 2 / 2 := by rw [hcsq]; ring
    have hb' : b = c / (2 * s) + 64 / s ^ 3 := rfl
    have hfin := step_final s c b (sharpS 0 b) (sharpS 1 b) (sharpS 2 b) (sharpS 4 b) T0 T1 T4 hs hc2 hc3 hb'
      (by
        have := sq2S0_upper b hb0
        rw [hpi] at this
        have e : 3 * c ^ 2 / 2 / 6 = c ^ 2 / 4 := by ring
        rw [e] at this; exact this)
      (by
        have := sq2S1_upper b hb0 hb1
        rw [hpi] at this
        have e : 3 * c ^ 2 / 2 / 3 = c ^ 2 / 2 := by ring
        rw [e] at this; exact this)
      (by
        have := sq2S2_lower b hb0 hb1
        rw [hpi] at this; exact this)
      (by
        have h4 := sharpS_high 4 hb0
        have hb2 : 0 < b / 2 := by positivity
        have h0u := sharpS0_upper (b / 2) hb2
        have hb2i : (b / 2)⁻¹ = 2 * b⁻¹ := by rw [inv_div]; field_simp
        have hx : 2 * b⁻¹ ≤ 4 * s / c := by
          have : 2 * (2 * s / c) = 4 * s / c := by ring
          linarith
        have hx0 : 0 ≤ 2 * b⁻¹ := by positivity
        have e0 : Real.pi ^ 2 / 6 * ((b / 2)⁻¹) ^ 2 + 1 / 24 ≤ 4 * s ^ 2 + 1 / 24 := by
          rw [hpi, hb2i]
          have hsq : (2 * b⁻¹) ^ 2 ≤ (4 * s / c) ^ 2 := pow_le_pow_left₀ hx0 hx 2
          have e1 : 3 * c ^ 2 / 2 / 6 * (4 * s / c) ^ 2 = 4 * s ^ 2 := by
            field_simp; ring
          have : 3 * c ^ 2 / 2 / 6 * (2 * b⁻¹) ^ 2 ≤ 3 * c ^ 2 / 2 / 6 * (4 * s / c) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
          linarith
        have hf : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
        rw [hf] at h4
        have hp4 : (2 * b⁻¹) ^ 4 ≤ (4 * s / c) ^ 4 := pow_le_pow_left₀ hx0 hx 4
        have hS0 : 0 ≤ sharpS 0 (b / 2) := sharpS_nonneg' 0 _
        have hA : 24 * (2 * b⁻¹) ^ 4 * sharpS 0 (b / 2) ≤
            24 * (4 * s / c) ^ 4 * sharpS 0 (b / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hS0
        have hB : 24 * (4 * s / c) ^ 4 * sharpS 0 (b / 2) ≤
            24 * (4 * s / c) ^ 4 * (4 * s ^ 2 + 1 / 24) :=
          mul_le_mul_of_nonneg_left (h0u.trans e0) (by positivity)
        linarith)
      (by
        have := Step3_T_le b hb0 0 n
        rw [hT0]; simpa using this)
      (by
        have := Step3_T_le b hb0 1 n
        rw [hT1]; simpa using this)
      (by
        have := Step3_T_le b hb0 4 n
        have hf : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
        rw [hf] at this; exact this)
    linarith
  -- pointwise
  have k3 : ∀ k ∈ Finset.Icc 1 n, ((sigma 1 k : ℝ) + 1) * gS ((n - k : ℕ) : ℝ) ≤
      G * (h k + t k) := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hkr : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hσ : (0 : ℝ) ≤ (sigma 1 k : ℝ) + 1 := by positivity
    have hup := up_point n s c ((sigma 1 k : ℝ) + 1) k hs hs2 hc2 hc3 hσ hk0 hkr
    have hph := phi_point s k hs hk0 (by rw [hs2]; exact hkr)
    rw [hs2] at hph
    have hL0 : 0 ≤ ((sigma 1 k : ℝ) + 1) *
        (Real.exp (c * Real.sqrt ((n : ℝ) - k)) / Real.sqrt ((n : ℝ) - k + 1)) := by
      positivity
    have hR0 : 0 ≤ phiS (n : ℝ) * Real.exp (-(64 / s ^ 3 * k)) := by positivity
    have hQ0 : 0 ≤ Real.exp (c * s) / Real.sqrt ((n : ℝ) + 1) *
        (((sigma 1 k : ℝ) + 1) * Real.exp (-(c / (2 * s) * k)) * upQ s c k) :=
      mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (upQ_pos s c k hs0 hk0).le)
    have hprod := mul_le_mul hup hph
      (le_trans (by norm_num) (phiS_ge _ (by linarith))) hQ0
    have hexp : Real.exp (-(c / (2 * s) * k)) * Real.exp (-(64 / s ^ 3 * k)) =
        Real.exp (-(b * k)) := by
      rw [← Real.exp_add, hb]; ring_nf
    have hmid : ((sigma 1 k : ℝ) + 1) * gS ((n - k : ℕ) : ℝ) ≤
        G * (((sigma 1 k : ℝ) + 1) * Real.exp (-(b * k)) * upQ s c k) := by
      rw [Nat.cast_sub hkn, hG, gS, ← hexp]
      calc _ = ((sigma 1 k : ℝ) + 1) *
            (Real.exp (c * Real.sqrt ((n : ℝ) - k)) / Real.sqrt ((n : ℝ) - k + 1)) *
            phiS ((n : ℝ) - k) := by ring
        _ ≤ _ := hprod
        _ = _ := by rw [hF]; ring
    have hsplit : ((sigma 1 k : ℝ) + 1) * Real.exp (-(b * k)) * upQ s c k ≤ h k + t k := by
      rw [hform]
      have := hupt k
      nlinarith
    exact hmid.trans (mul_le_mul_of_nonneg_left hsplit hG0)
  calc _ ≤ ∑ k ∈ Finset.Icc 1 n, G * (h k + t k) := Finset.sum_le_sum k3
    _ = G * (∑ k ∈ Finset.Icc 1 n, h k + ∑ k ∈ Finset.Icc 1 n, t k) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ G * (n : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hG0
        rw [htsum']; linarith
    _ = _ := by rw [mul_comm]

end RingCSP.SumSq3
