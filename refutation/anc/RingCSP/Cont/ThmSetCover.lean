module

public import RingCSP.Cont.SCTopRuns
public import RingCSP.Cont.SCTopPolyT
public import RingCSP.Cont.SCRate
public import RingCSP.Cont.SCAnswer
public import RingCSP.Cont.SCParams
public import RingCSP.Cont.IOBridge
public import RingCSP.Unif.UKC1
public import RingCSP.Unif.UPTabPolyT

@[expose] public section

namespace RingCSP.Cont.SC

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Unif Groundwork

private theorem T15_arith (c C e : ℕ) (c₀ r : ℝ) (hr : 0 ≤ r) (hc₀ : 0 < c₀) (Λ P T : ℕ)
    (hT : T ≤ c * (Λ * (P + 2)) ^ e)
    (hΛ : (Λ : ℝ) ≤ C * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C) :
    T ≤ c * (2 * C) ^ e * ⌈(2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r)⌉₊ * (P + 1) ^ ((C + 1) * e) := by
  set a : ℝ := (2 : ℝ) ^ (c₀ * r) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow (by norm_num) (mul_nonneg hc₀.le hr)
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have h1 : (T : ℝ) ≤ c * ((Λ : ℝ) * ((P : ℝ) + 2)) ^ e := by exact_mod_cast hT
  have h2 : (Λ : ℝ) * ((P : ℝ) + 2) ≤ (2 * C) * a * ((P : ℝ) + 1) ^ (C + 1) := by
    calc (Λ : ℝ) * ((P : ℝ) + 2) ≤ (C * a * ((P : ℝ) + 1) ^ C) * (2 * ((P : ℝ) + 1)) :=
          mul_le_mul hΛ (by linarith) (by positivity) (by positivity)
      _ = (2 * C) * a * ((P : ℝ) + 1) ^ (C + 1) := by ring
  have h3 : a ^ e ≤ (2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r) := by
    calc a ^ e ≤ a ^ (e + 1) := pow_le_pow_right₀ ha1 (by omega)
      _ = (2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r) := by
        rw [ha, ← Real.rpow_mul_natCast (by norm_num)]
        congr 1
        ring
  have h4 := Nat.le_ceil ((2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r))
  have h5 : (T : ℝ) ≤ c * (2 * C) ^ e * ⌈(2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r)⌉₊ *
      ((P : ℝ) + 1) ^ ((C + 1) * e) := by
    calc (T : ℝ) ≤ c * ((2 * C) * a * ((P : ℝ) + 1) ^ (C + 1)) ^ e :=
          h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 e)
            (by positivity))
      _ = c * (2 * C) ^ e * a ^ e * ((P : ℝ) + 1) ^ ((C + 1) * e) := by
        rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ c * (2 * C) ^ e * ⌈(2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r)⌉₊ *
          ((P : ℝ) + 1) ^ ((C + 1) * e) := by
        gcongr
        exact h3.trans h4
  exact_mod_cast h5

private theorem T15_rate_nonneg (k n : ℕ) (hκ : (k : ℝ) / Real.sqrt (Real.logb 2 n) ≤ 1 / 3) :
    0 ≤ scRate k n := by
  unfold scRate
  have hκ0 : 0 ≤ (k : ℝ) / Real.sqrt (Real.logb 2 n) := by positivity
  apply mul_nonneg (mul_nonneg hκ0 ?_) (Nat.cast_nonneg n)
  rcases hκ0.eq_or_lt with h | h
  · rw [← h]; simp
  · apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ h]
    linarith

/-- **`thm:setcover`** (time part). -/
theorem thm_setcover : ThmSetCover := by
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, c', hc', c, e, hrun⟩ := scTopM_runs c1 hc1 cp
  obtain ⟨c₀, hc₀, n0, C, hlam⟩ := scLam_le c' hc'
  obtain ⟨hP⟩ := scTopM_isPolyT c1 cp x0 n0 htab
  have hc₀' : 0 < ((e + 1 : ℕ) : ℝ) * c₀ := by positivity
  obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, hTM⟩ :=
    io_bridge (scTopM c1 cp x0 n0) (((e + 1 : ℕ) : ℝ) * c₀) hc₀' (c * (2 * C) ^ e) ((C + 1) * e)
  refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, ?_⟩
  intro I k hwf hn hk hκ hsets
  obtain ⟨hℓ1, hℓ2⟩ := scL_facts I.n k hn hk hκ
  obtain ⟨hKk, -, -⟩ := scK_le I k hk hsets
  have hpar : n0 ≤ I.n → 1 ≤ scL I.n ∧ 2 * scK I * scL I.n ≤ I.n := by
    intro _
    refine ⟨hℓ1, le_trans ?_ hℓ2⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hKk)
  refine ⟨scAnswer I n0, scAnswer_correct I n0 hwf hpar, ?_⟩
  obtain ⟨T, S, hr, hT, hS⟩ := hrun n0 I hwf hpar
  have hL := hlam I k hwf hn hk hκ hsets
  have hrate := T15_rate_nonneg k I.n hκ
  have hL' : (scLam c' n0 I : ℝ) ≤ C * (2 : ℝ) ^ (c₀ * scRate k I.n) *
      (((I.n + I.W + (encNats I.nats).length : ℕ) : ℝ) + 1) ^ C := by
    push_cast; exact hL
  have hT' := T15_arith c C e c₀ (scRate k I.n) hrate hc₀ (scLam c' n0 I)
    (I.n + I.W + (encNats I.nats).length) T hT hL'
  have hS' := T15_arith c C e c₀ (scRate k I.n) hrate hc₀ (scLam c' n0 I)
    (I.n + I.W + (encNats I.nats).length) S hS hL'
  have := hTM (encNats I.nats) (optWord (scAnswer I n0)) (scRate k I.n)
    (I.n + I.W + (encNats I.nats).length) T S hrate (by omega) hr
    (by simpa [mul_assoc] using hT') (by simpa [mul_assoc] using hS')
  exact this

end RingCSP.Cont.SC
