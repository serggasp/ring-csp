module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.SumSquares

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Rcsp RingCSP.Rcsp.Pc

private theorem sosPL_cHR_pos : 0 < cHR := by
  unfold cHR; positivity

private theorem sosPL_polyM_nonneg (a : ℝ) (ha : 0 ≤ a) : 0 ≤ polyM a := by
  unfold polyM; have := sosPL_cHR_pos; positivity

/-- `a log(y² + 2) ≤ (c/2) y + M_a` for `y ≥ 0`. -/
private theorem sosPL_tangent (a y : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    a * Real.log (y ^ 2 + 2) ≤ cHR / 2 * y + polyM a := by
  have hc := sosPL_cHR_pos
  rcases ha.eq_or_lt with h0 | hapos
  · subst h0; simp only [zero_mul]; have := sosPL_polyM_nonneg 0 le_rfl; positivity
  have h1 : Real.log (y ^ 2 + 2) ≤ 2 * Real.log (y + 2) := by
    rw [← Real.log_rpow (by positivity)]
    apply Real.log_le_log (by positivity)
    norm_num; nlinarith
  set k := 4 * a / cHR with hk
  have hkpos : 0 < k := by positivity
  -- log u ≤ u/k + log k - 1
  have h2 : Real.log (y + 2) ≤ (y + 2) / k + Real.log k - 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < (y + 2) / k by positivity)
    rw [Real.log_div (by positivity) hkpos.ne'] at this
    linarith
  have h3 : a * Real.log (y ^ 2 + 2) ≤ 2 * a * ((y + 2) / k + Real.log k - 1) := by
    nlinarith
  have h4 : 2 * a * ((y + 2) / k) = cHR / 2 * y + cHR := by
    rw [hk]; field_simp; ring
  have h5 : 2 * a * Real.log k ≤ 2 * a * |Real.log k| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  unfold polyM
  rw [← hk]
  nlinarith

private theorem sosPL_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : PartLower a b) (lam : ℕ)
    (hlam : 1 ≤ lam) :
    sosBound lam ≤ polyC a b * (2 : ℝ) ^ (Real.sqrt 2 * lam) *
        ((lam : ℝ) + 2) ^ (4 + 2 * Real.sqrt 2 * a) := by
  have hc := sosPL_cHR_pos
  have hM := sosPL_polyM_nonneg a ha
  set h := hLam lam with hhdef
  obtain ⟨h2, -, hmin⟩ := hch_spec lam
  change 2 ≤ h at h2
  change h = 2 ∨ (pcount (h - 1) : ℝ) < 2 ^ lam at hmin
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast h2
  -- log p(h-1) ≤ λ log 2
  have hp : Real.log (Fintype.card (Nat.Partition (h - 1))) ≤ lam * Real.log 2 := by
    rcases hmin with h2' | hlt
    · rw [h2']
      have : Fintype.card (Nat.Partition (2 - 1)) = 1 := by decide
      rw [this]; simp; positivity
    · have hpos : (0 : ℝ) < Fintype.card (Nat.Partition (h - 1)) := by
        exact_mod_cast Fintype.card_pos
      rw [← Real.log_pow]
      exact Real.log_le_log hpos (by simpa [pcount] using hlt.le)
  have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  set y := Real.sqrt ((h : ℝ) - 1) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y ^ 2 = (h : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hy1 : 1 ≤ y := by
    nlinarith
  have hP1 := hP (h - 1)
  rw [hcast, ← hy, show (h : ℝ) - 1 + 2 = y ^ 2 + 2 by linarith [hy2]] at hP1
  have hT := sosPL_tangent a y ha hy0
  -- c y ≤ λ log 2 + a log(h+1) + b
  have hcy : cHR * y ≤ lam * Real.log 2 + a * Real.log (y ^ 2 + 2) + b := by linarith
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlamR : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  -- y ≤ (2/c)(λ log2 + M + b)
  have hyle : y ≤ 2 / cHR * (lam * Real.log 2 + polyM a + b) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  have hK : y ^ 2 + 2 ≤ polyK a b * ((lam : ℝ) + 2) ^ 2 := by
    unfold polyK
    have hA : lam * Real.log 2 + polyM a + b ≤ (b + polyM a + 1) * ((lam : ℝ) + 2) := by
      nlinarith
    have hA0 : 0 ≤ lam * Real.log 2 + polyM a + b := by positivity
    have : y ^ 2 ≤ (2 / cHR) ^ 2 * (b + polyM a + 1) ^ 2 * ((lam : ℝ) + 2) ^ 2 := by
      calc y ^ 2 ≤ (2 / cHR * (lam * Real.log 2 + polyM a + b)) ^ 2 := by gcongr
        _ ≤ (2 / cHR * ((b + polyM a + 1) * ((lam : ℝ) + 2))) ^ 2 := by gcongr
        _ = _ := by ring
    nlinarith
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hhy : (h : ℝ) = y ^ 2 + 1 := by linarith
  set u := y ^ 2 + 2 with hu
  have hu0 : 0 < u := by positivity
  -- 2π√(h/3) = √2 c √h
  have hsq : 2 * Real.pi * Real.sqrt ((h : ℝ) / 3) = Real.sqrt 2 * cHR * Real.sqrt h := by
    unfold cHR
    have e1 : Real.sqrt 2 * Real.sqrt (2 / 3) = 2 * Real.sqrt (1 / 3) := by
      rw [← Real.sqrt_mul (by norm_num)]
      rw [show (2 : ℝ) * (2 / 3) = 2 ^ 2 * (1 / 3) by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have e2 : Real.sqrt ((h : ℝ) / 3) = Real.sqrt (1 / 3) * Real.sqrt h := by
      rw [← Real.sqrt_mul (by norm_num)]; ring_nf
    rw [e2]
    calc 2 * Real.pi * (Real.sqrt (1 / 3) * Real.sqrt h)
        = Real.pi * (2 * Real.sqrt (1 / 3)) * Real.sqrt h := by ring
      _ = _ := by rw [← e1]; ring
  have hsh : Real.sqrt h ≤ y + 1 / 2 := by
    rw [Real.sqrt_le_iff]; constructor
    · positivity
    · nlinarith
  have hexp : 2 * Real.pi * Real.sqrt ((h : ℝ) / 3) ≤
      Real.sqrt 2 * Real.log 2 * lam + Real.sqrt 2 * a * Real.log u +
        (cHR / Real.sqrt 2 + Real.sqrt 2 * b) := by
    rw [hsq]
    have e3 : cHR / Real.sqrt 2 = Real.sqrt 2 * cHR * (1 / 2) := by
      field_simp; linarith [hs2sq]
    rw [e3]
    have : Real.sqrt 2 * cHR * Real.sqrt h ≤ Real.sqrt 2 * cHR * (y + 1 / 2) := by gcongr
    have : Real.sqrt 2 * (cHR * y) ≤
        Real.sqrt 2 * (lam * Real.log 2 + a * Real.log u + b) := by gcongr
    nlinarith
  have hpoly : (4 * (h : ℝ) + 1) * (2 * (h : ℝ) + 1) ≤ 8 * u ^ 2 := by
    rw [hhy, hu]; nlinarith
  -- `u^{2+√2a} ≤ K^{2+√2a} (λ+2)^{4+2√2a}`
  have hKpos : 0 < polyK a b := by unfold polyK; positivity
  have hupow : u ^ (2 + Real.sqrt 2 * a) ≤
      polyK a b ^ (2 + Real.sqrt 2 * a) * ((lam : ℝ) + 2) ^ (4 + 2 * Real.sqrt 2 * a) := by
    calc u ^ (2 + Real.sqrt 2 * a) ≤ (polyK a b * ((lam : ℝ) + 2) ^ 2) ^ (2 + Real.sqrt 2 * a) := by
          gcongr
      _ = _ := by
        rw [Real.mul_rpow hKpos.le (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        congr 2; push_cast; ring
  have hsplit : u ^ (2 + Real.sqrt 2 * a) = u ^ 2 * Real.exp (Real.sqrt 2 * a * Real.log u) := by
    rw [Real.rpow_add hu0, show (u : ℝ) ^ (2 : ℝ) = u ^ 2 by norm_cast, Real.rpow_def_of_pos hu0]
    ring_nf
  have h2pow : (2 : ℝ) ^ (Real.sqrt 2 * lam) = Real.exp (Real.sqrt 2 * Real.log 2 * lam) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  unfold sosBound polyC
  rw [← hhdef, h2pow]
  calc (4 * (h : ℝ) + 1) * (2 * (h : ℝ) + 1) * Real.exp (2 * Real.pi * Real.sqrt (h / 3))
      ≤ 8 * u ^ 2 * Real.exp (Real.sqrt 2 * Real.log 2 * lam + Real.sqrt 2 * a * Real.log u +
          (cHR / Real.sqrt 2 + Real.sqrt 2 * b)) := by
        gcongr
    _ = 8 * Real.exp (cHR / Real.sqrt 2 + Real.sqrt 2 * b) * Real.exp (Real.sqrt 2 * Real.log 2 * lam)
          * u ^ (2 + Real.sqrt 2 * a) := by
        rw [hsplit, Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hupow
          (show 0 ≤ 8 * Real.exp (cHR / Real.sqrt 2 + Real.sqrt 2 * b) *
            Real.exp (Real.sqrt 2 * Real.log 2 * lam) by positivity)
        exact this.trans (le_of_eq (by ring))

theorem sos_polylog_of (a b : ℝ) : SosPolylogOf a b := by
  intro ha hb hP lam hlam
  obtain ⟨F, F', hF⟩ := sumSq_identity lam
  exact ⟨_, F, F', hF, le_trans (sum_kPc_le_bound lam hlam) (sosPL_bound a b ha hb hP lam hlam)⟩

end RingCSP.A3
