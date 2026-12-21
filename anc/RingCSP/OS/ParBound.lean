module

public import RingCSP.OS.ParFind

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

/-- `D = 4^k k + 1` (with `k = m + 1`), as a real. -/
noncomputable def P13_D (m : ℕ) : ℝ := (4 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) + 1

/-- `K = 1 + log(2D) / log 2`. -/
noncomputable def P13_K (m : ℕ) : ℝ := 1 + Real.log (2 * P13_D m) / Real.log 2

/-- The constant `C = 8 D K`. -/
noncomputable def P13_C (m : ℕ) : ℝ := 8 * P13_D m * P13_K m

/-- `x ≤ A (log x + 1)` implies `x ≤ 2 A log(2A)` for `x > 0`, `A > 0`. -/
theorem P13_aux (x A : ℝ) (hx : 0 < x) (hA : 0 < A) (h : x ≤ A * (Real.log x + 1)) :
    x ≤ 2 * A * Real.log (2 * A) := by
  have h1 : Real.log (x / (2 * A)) ≤ x / (2 * A) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hx.ne' (by positivity)] at h1
  have h2 : A * (Real.log x + 1) ≤ A * (x / (2 * A) + Real.log (2 * A)) :=
    mul_le_mul_of_nonneg_left (by linarith) hA.le
  have h3 : A * (x / (2 * A) + Real.log (2 * A)) = x / 2 + A * Real.log (2 * A) := by
    field_simp
  linarith

/-- The geometric sum: `Σ_{i<j+1} M^i ≤ (j+1) M^j` for `M ≥ 1`. -/
theorem P13_geo_le (j M : ℕ) (hM : 1 ≤ M) : geo (j + 1) M ≤ (j + 1) * M ^ j := by
  induction j with
  | zero => simp [geo]
  | succ j ih =>
    have hpow : M ^ j ≤ M ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : (j + 1) * M ^ j ≤ (j + 1) * M ^ (j + 1) := Nat.mul_le_mul_left _ hpow
    rw [geo]
    rw [pow_succ M j] at h1 hpow ⊢
    nlinarith [ih, h1, hpow]

/-- `parM` is a power of two. -/
theorem P13_pow (k p q : ℕ) : ∃ t, parM k p q = 2 ^ t := by
  unfold parM
  cases hf : List.find? (fun t => decide (1 ≤ t) && okT k p q (candM k q t))
      (List.range (tBL k q).length) with
  | none => exact ⟨1, by simp⟩
  | some t => exact ⟨min t (tBL k q).length, by simp [candM]⟩

/-- `1 ≤ oaiOrder p q` for `1 ≤ p ≤ q`. -/
theorem P13_oai_ge (p q : ℕ) (hp : 1 ≤ p) (hpq : p ≤ q) : 1 ≤ oaiOrder p q := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (q : ℝ) / p := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by rw [hs, le_div_iff₀ hpR]; linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2s : Real.log 2 ≤ Real.log (2 * s) := Real.log_le_log (by norm_num) (by linarith)
  have hO : oaiOrder p q = s * (Real.log (2 * s) / Real.log 2) := by
    unfold oaiOrder
    rw [Real.logb, hs, mul_div_assoc]
  have hq : 1 ≤ Real.log (2 * s) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]; linarith
  rw [hO]
  nlinarith [hq, hs1]

/-- The key estimate: if the test fails at `2^u`, then `2^(u+1) ≤ C · oaiOrder`. -/
theorem P13_key (m p q u : ℕ) (hp : 1 ≤ p) (hpq : p ≤ q) (h : okT (m + 1) p q (2 ^ u) = false) :
    (2 : ℝ) ^ (u + 1) ≤ P13_C m * oaiOrder p q := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (q : ℝ) / p := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by rw [hs, le_div_iff₀ hpR]; linarith
  have hs0 : 0 ≤ s := by linarith
  have hD1 : 1 ≤ P13_D m := by
    unfold P13_D
    have : (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) := by positivity
    linarith
  have hDpos : 0 < P13_D m := by linarith
  -- the natural-number inequality
  have hlt : p * 2 ^ u < q * (Gam (m + 1) * Nat.size (Cc (m + 1) (2 ^ u) * 2 ^ u) + 2) := by
    unfold okT at h
    rw [decide_eq_false_iff_not] at h
    exact not_le.mp h
  have hS := ParFind_size_CM m u
  have hG := ParFind_Gam_lt m
  have hbound : Gam (m + 1) * Nat.size (Cc (m + 1) (2 ^ u) * 2 ^ u) + 2
      ≤ (4 ^ (m + 1) * (m + 1) + 1) * (u + 2) := by
    have := Nat.mul_le_mul hG.le hS
    nlinarith [this]
  have hN : p * 2 ^ u < q * ((4 ^ (m + 1) * (m + 1) + 1) * (u + 2)) :=
    lt_of_lt_of_le hlt (Nat.mul_le_mul_left q hbound)
  have hR : (p : ℝ) * 2 ^ u < (q : ℝ) * (P13_D m * ((u : ℝ) + 2)) := by
    unfold P13_D
    exact_mod_cast hN
  have hs2 : (2 : ℝ) ^ u < s * (P13_D m * ((u : ℝ) + 2)) := by
    rw [hs, div_mul_eq_mul_div, lt_div_iff₀ hpR]
    linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2a := Real.log_two_gt_d9
  have hlog2b := Real.log_two_lt_d9
  have hx : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
  have hlogx : Real.log ((2 : ℝ) ^ u) = (u : ℝ) * Real.log 2 := by
    rw [Real.log_pow]
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hu2 : (u : ℝ) ≤ 2 * Real.log ((2 : ℝ) ^ u) := by
    rw [hlogx]
    have h12 : (0 : ℝ) ≤ (u : ℝ) * (2 * Real.log 2 - 1) := mul_nonneg hu0 (by linarith)
    linarith
  have hsD : 0 ≤ s * P13_D m := mul_nonneg hs0 hDpos.le
  have h2' : P13_D m * ((u : ℝ) + 2) ≤ P13_D m * (2 * (Real.log ((2 : ℝ) ^ u) + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hDpos.le
  have h2 : s * (P13_D m * ((u : ℝ) + 2)) ≤ s * (P13_D m * (2 * (Real.log ((2 : ℝ) ^ u) + 1))) :=
    mul_le_mul_of_nonneg_left h2' hs0
  have hA : (2 : ℝ) ^ u ≤ (2 * s * P13_D m) * (Real.log ((2 : ℝ) ^ u) + 1) := by
    linarith [hs2, h2]
  have hA0 : 0 < 2 * s * P13_D m := by
    have : 0 < s := by linarith
    positivity
  have hAlem := P13_aux ((2 : ℝ) ^ u) (2 * s * P13_D m) hx hA0 hA
  -- bound of the logarithm
  have hl2s : Real.log 2 ≤ Real.log (2 * s) := Real.log_le_log (by norm_num) (by linarith)
  have hl2D : 0 ≤ Real.log (2 * P13_D m) := Real.log_nonneg (by linarith)
  have hkey : Real.log (2 * P13_D m) ≤ Real.log (2 * P13_D m) / Real.log 2 * Real.log (2 * s) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hl2s hl2D
  have hlog4 : Real.log (2 * (2 * s * P13_D m)) ≤ P13_K m * Real.log (2 * s) := by
    have e : 2 * (2 * s * P13_D m) = (2 * s) * (2 * P13_D m) := by ring
    rw [e, Real.log_mul (by linarith : (0 : ℝ) < 2 * s).ne' (by linarith : (0 : ℝ) < 2 * P13_D m).ne']
    unfold P13_K
    linarith [hkey]
  have hfin1 : (2 : ℝ) ^ (u + 1) ≤ 8 * (s * P13_D m) * (P13_K m * Real.log (2 * s)) := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left hlog4 (by linarith : (0 : ℝ) ≤ 8 * (s * P13_D m))
    linarith [hAlem, this]
  -- from `s log(2s)` to the order
  have hOnn : 0 ≤ s * (Real.log (2 * s) / Real.log 2) :=
    mul_nonneg hs0 (div_nonneg (by linarith) hlog2.le)
  have hO : oaiOrder p q = s * (Real.log (2 * s) / Real.log 2) := by
    unfold oaiOrder
    rw [Real.logb, hs, mul_div_assoc]
  have hsl : s * Real.log (2 * s) ≤ oaiOrder p q := by
    rw [hO]
    have e : s * Real.log (2 * s) = s * (Real.log (2 * s) / Real.log 2) * Real.log 2 := by
      rw [mul_assoc, div_mul_cancel₀ _ hlog2.ne']
    rw [e]
    exact mul_le_of_le_one_right hOnn (by linarith)
  have hK0 : 0 ≤ P13_K m := by
    unfold P13_K
    have := div_nonneg hl2D hlog2.le
    linarith
  have hDK : 0 ≤ 8 * P13_D m * P13_K m := by
    have : 0 ≤ P13_D m := hDpos.le
    positivity
  have hmul := mul_le_mul_of_nonneg_left hsl hDK
  unfold P13_C
  linarith [hfin1, hmul]

theorem par_bound (k : ℕ) (hk : 2 ≤ k) : ∃ c : ℕ, ∀ p q : ℕ, 1 ≤ p → p ≤ q →
    (parM k p q : ℝ) ≤ c * oaiOrder p q ∧
      ((2 * geo k (parM k p q) : ℕ) : ℝ) ≤ c * oaiOrder p q ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hD1 : 1 ≤ P13_D m := by
    unfold P13_D
    have : (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) := by positivity
    linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2a := Real.log_two_gt_d9
  have hK1 : 1 ≤ P13_K m := by
    unfold P13_K
    have : 0 ≤ Real.log (2 * P13_D m) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
    linarith
  have hC8 : 8 ≤ P13_C m := by
    have h1 : 1 ≤ P13_D m * P13_K m := one_le_mul_of_one_le_of_one_le hD1 hK1
    unfold P13_C
    nlinarith [h1]
  have hC0 : 0 ≤ P13_C m := by linarith
  obtain ⟨c, hcR⟩ : ∃ c : ℕ, P13_C m + 2 * ((m : ℝ) + 1) * P13_C m ^ m + 2 ≤ c :=
    ⟨⌈P13_C m + 2 * ((m : ℝ) + 1) * P13_C m ^ m + 2⌉₊, Nat.le_ceil _⟩
  refine ⟨c, fun p q hp hpq => ?_⟩
  have hO1 : 1 ≤ oaiOrder p q := P13_oai_ge p q hp hpq
  have hO0 : 0 ≤ oaiOrder p q := by linarith
  have hM : (parM (m + 1) p q : ℝ) ≤ P13_C m * oaiOrder p q := by
    have hmin := parM_min (k := m + 1) (p := p) (q := q) (by omega) hp hpq
    obtain ⟨t, ht⟩ := P13_pow (m + 1) p q
    rcases hmin with h2 | ⟨h4, _, hok⟩
    · rw [h2]
      push_cast
      calc (2 : ℝ) ≤ P13_C m := by linarith
        _ ≤ P13_C m * oaiOrder p q := le_mul_of_one_le_right hC0 hO1
    · rw [ht] at h4 hok
      have ht1 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · rw [h0] at h4; norm_num at h4
        · exact h0
      obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      have hdiv : 2 ^ (u + 1) / 2 = 2 ^ u := by
        rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      rw [hdiv] at hok
      rw [ht]
      push_cast
      exact P13_key m p q u hp hpq hok
  have hM1 : 1 ≤ parM (m + 1) p q := by
    obtain ⟨t, ht⟩ := P13_pow (m + 1) p q
    rw [ht]
    exact Nat.one_le_two_pow
  have hgeo : 2 * geo (m + 1) (parM (m + 1) p q) ≤ 2 * ((m + 1) * parM (m + 1) p q ^ m) :=
    Nat.mul_le_mul_left 2 (P13_geo_le m _ hM1)
  have hB : ((2 * geo (m + 1) (parM (m + 1) p q) : ℕ) : ℝ)
      ≤ 2 * (((m : ℝ) + 1) * (parM (m + 1) p q : ℝ) ^ m) := by
    exact_mod_cast hgeo
  have hMpow : (parM (m + 1) p q : ℝ) ^ m ≤ (P13_C m * oaiOrder p q) ^ m :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hM m
  have hB2 : 2 * (((m : ℝ) + 1) * (parM (m + 1) p q : ℝ) ^ m)
      ≤ 2 * ((m : ℝ) + 1) * P13_C m ^ m * oaiOrder p q ^ m := by
    calc 2 * (((m : ℝ) + 1) * (parM (m + 1) p q : ℝ) ^ m)
        = 2 * ((m : ℝ) + 1) * (parM (m + 1) p q : ℝ) ^ m := by ring
      _ ≤ 2 * ((m : ℝ) + 1) * ((P13_C m * oaiOrder p q) ^ m) :=
          mul_le_mul_of_nonneg_left hMpow (by positivity)
      _ = 2 * ((m : ℝ) + 1) * P13_C m ^ m * oaiOrder p q ^ m := by rw [mul_pow]; ring
  have hcm : 2 * ((m : ℝ) + 1) * P13_C m ^ m ≤ (c : ℝ) := by
    nlinarith [hcR, hC0, pow_nonneg hC0 m]
  have hcC : P13_C m ≤ (c : ℝ) := by
    have : 0 ≤ 2 * ((m : ℝ) + 1) * P13_C m ^ m :=
      mul_nonneg (by positivity) (pow_nonneg hC0 m)
    linarith [hcR]
  refine ⟨le_trans hM (mul_le_mul_of_nonneg_right hcC hO0), ?_⟩
  simp only [Nat.add_sub_cancel]
  calc ((2 * geo (m + 1) (parM (m + 1) p q) : ℕ) : ℝ)
      ≤ 2 * ((m : ℝ) + 1) * P13_C m ^ m * oaiOrder p q ^ m := hB.trans hB2
    _ ≤ (c : ℝ) * oaiOrder p q ^ m :=
        mul_le_mul_of_nonneg_right hcm (pow_nonneg hO0 m)

end RingCSP.OS
