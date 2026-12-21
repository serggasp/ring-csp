module

public import RingCSP.Chrom.ChDefs
public import RingCSP.Chrom.SmallRate
public import RingCSP.Chrom.LargeRate

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

/-- **H24.** -/
theorem bodyMax_le : ∃ A : ℝ, 0 < A ∧ ∀ c : ℝ, 0 < c → ∀ m : ℕ,
    (bodyMax c m : ℝ) ≤ 2 * (2 : ℝ) ^ (A * (c + 1) * chRate m) := by
  obtain ⟨A₁, hA₁, h1⟩ := small_exp_le
  obtain ⟨A₂, hA₂, h2⟩ := large_pow_le
  refine ⟨A₁ + A₂, by linarith, fun c hc m => ?_⟩
  have hR : 0 ≤ chRate m := chRate_nonneg m
  have hc1 : 0 ≤ c + 1 := by linarith
  set B : ℝ := (A₁ + A₂) * (c + 1) * chRate m with hB
  -- the exponent comparisons
  have hAB1 : A₁ * c * chRate m ≤ B := by
    rw [hB]
    have e1 : 0 ≤ A₁ * chRate m := mul_nonneg hA₁.le hR
    have e2 : 0 ≤ A₂ * (c + 1) * chRate m := mul_nonneg (mul_nonneg hA₂.le hc1) hR
    nlinarith
  have hAB2 : A₂ * chRate m ≤ B := by
    rw [hB]
    have e1 : 0 ≤ A₁ * (c + 1) * chRate m := mul_nonneg (mul_nonneg hA₁.le hc1) hR
    have e2 : 0 ≤ A₂ * c * chRate m := mul_nonneg (mul_nonneg hA₂.le hc.le) hR
    nlinarith
  have hB0 : 0 ≤ B := by
    have := mul_nonneg hR (mul_nonneg (add_nonneg hA₁.le hA₂.le) hc1)
    rw [hB]; linarith [this, mul_comm (chRate m) ((A₁ + A₂) * (c + 1))]
  -- each `bodyLam c m q` is at most `2 · 2^B`
  have hlam : ∀ q : ℕ, (bodyLam c m q : ℝ) ≤ 2 * (2 : ℝ) ^ B := by
    intro q
    unfold bodyLam
    split_ifs with hq
    · -- small `q`
      have hx0 : 0 ≤ c * m * (2 * Real.logb 2 q) / Real.sqrt (Real.logb 2 (2 + (m : ℝ))) := by
        apply div_nonneg _ (Real.sqrt_nonneg _)
        apply mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg m))
        apply mul_nonneg (by norm_num)
        rcases Nat.eq_zero_or_pos q with h0 | hpos
        · simp [h0]
        · exact Real.logb_nonneg (by norm_num)
            (by exact_mod_cast hpos)
      set x := c * m * (2 * Real.logb 2 q) / Real.sqrt (Real.logb 2 (2 + (m : ℝ))) with hx
      have hxA : x ≤ A₁ * c * chRate m := h1 c hc.le m q hq
      have hone : (1 : ℝ) ≤ (2 : ℝ) ^ x := Real.one_le_rpow (by norm_num) hx0
      have hceil : (⌈(2 : ℝ) ^ x⌉₊ : ℝ) < (2 : ℝ) ^ x + 1 := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ x)
        exact_mod_cast this
      have hpow : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ B :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (hxA.trans hAB1)
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ B := by positivity
      linarith
    · -- large `q`
      have h := h2 m q (not_le.mp hq)
      have hpow : (2 : ℝ) ^ (A₂ * chRate m) ≤ (2 : ℝ) ^ B :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hAB2
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ B := by positivity
      push_cast at h ⊢
      linarith
  -- the maximum over the list is at most the bound
  have hlist : ∀ l : List ℕ, (∀ x ∈ l, (x : ℝ) ≤ 2 * (2 : ℝ) ^ B) →
      ((l.foldr max 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ B := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.foldr_nil, Nat.cast_one]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ B := Real.one_le_rpow (by norm_num) hB0
      linarith
    | cons a t ih =>
      intro h
      simp only [List.foldr_cons]
      rw [Nat.cast_max]
      exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
  unfold bodyMax
  apply hlist
  intro x hx
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
  exact hlam q

end RingCSP.Chrom
