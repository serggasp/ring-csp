module

public import RingCSP.A3.SumSquares
public import RingCSP.A3.PartLowerSharp
public import RingCSP.SpecSumSquares2
public import RingCSP.SumSq2.PartSum
public import RingCSP.SumSq2.CountSum

@[expose] public section

namespace RingCSP.SumSq2

open RingCSPSpecA3 RingCSPSpecSumSquares2 RingCSP.A3 RingCSP.Rcsp RingCSP.Rcsp.Pc

private lemma Polylog2_c_bounds : 2 ≤ cHR ∧ cHR ≤ 3 := by
  have h : cHR ^ 2 = 2 * Real.pi ^ 2 / 3 := by
    unfold cHR; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  have hc0 : 0 ≤ cHR := by unfold cHR; positivity
  constructor <;> nlinarith

private theorem Polylog2_polyM_nonneg : 0 ≤ polyM 1 := by
  have hc : 0 < cHR := by unfold cHR; positivity
  unfold polyM; positivity

/-- `log(y² + 2) ≤ (c/2) y + M_1` for `y ≥ 0` (copy of `sosPL_tangent`, `a = 1`). -/
private theorem Polylog2_tangent (y : ℝ) (hy : 0 ≤ y) :
    Real.log (y ^ 2 + 2) ≤ cHR / 2 * y + polyM 1 := by
  have hc : 0 < cHR := by unfold cHR; positivity
  have h1 : Real.log (y ^ 2 + 2) ≤ 2 * Real.log (y + 2) := by
    rw [← Real.log_rpow (by positivity)]
    apply Real.log_le_log (by positivity)
    norm_num; nlinarith
  set k := 4 * 1 / cHR with hk
  have hkpos : 0 < k := by positivity
  have h2 : Real.log (y + 2) ≤ (y + 2) / k + Real.log k - 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < (y + 2) / k by positivity)
    rw [Real.log_div (by positivity) hkpos.ne'] at this
    linarith
  have h4 : 2 * 1 * ((y + 2) / k) = cHR / 2 * y + cHR := by
    rw [hk]; field_simp; ring
  have h5 : Real.log k ≤ |Real.log k| := le_abs_self _
  unfold polyM
  rw [← hk]
  nlinarith

/-- The count `Σ_{θ ≤ 4h} kPc λ θ ≤ polyC 1 300000 · 2^{√2λ} · (λ+2)^{2+2√2}`. -/
theorem count_le_polylog2 (lam : ℕ) (hlam : 1 ≤ lam) :
    ((∑ θ ∈ Finset.range (4 * hch lam + 1), kPc lam θ : ℕ) : ℝ) ≤
      polyC 1 300000 * (2 : ℝ) ^ (Real.sqrt 2 * lam) * ((lam : ℝ) + 2) ^ (2 + 2 * Real.sqrt 2) := by
  obtain ⟨hc2, hc3⟩ := Polylog2_c_bounds
  have hc : 0 < cHR := by linarith
  have hM := Polylog2_polyM_nonneg
  obtain ⟨h2, -, hmin⟩ := hch_spec lam
  set h := hch lam with hhdef
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast h2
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
  have hy1 : 1 ≤ y := by nlinarith
  have hP1 := thm_part_lower_sharp_explicit (h - 1)
  rw [hcast, ← hy, show (h : ℝ) - 1 + 2 = y ^ 2 + 2 by linarith [hy2]] at hP1
  have hT := Polylog2_tangent y hy0
  have hcy : cHR * y ≤ lam * Real.log 2 + Real.log (y ^ 2 + 2) + 300000 := by linarith
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlamR : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hyle : y ≤ 2 / cHR * (lam * Real.log 2 + polyM 1 + 300000) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  have hK : y ^ 2 + 2 ≤ polyK 1 300000 * ((lam : ℝ) + 2) ^ 2 := by
    unfold polyK
    have hA : lam * Real.log 2 + polyM 1 + 300000 ≤ (300000 + polyM 1 + 1) * ((lam : ℝ) + 2) := by
      nlinarith
    have hA0 : 0 ≤ lam * Real.log 2 + polyM 1 + 300000 := by positivity
    have : y ^ 2 ≤ (2 / cHR) ^ 2 * (300000 + polyM 1 + 1) ^ 2 * ((lam : ℝ) + 2) ^ 2 := by
      calc y ^ 2 ≤ (2 / cHR * (lam * Real.log 2 + polyM 1 + 300000)) ^ 2 := by gcongr
        _ ≤ (2 / cHR * ((300000 + polyM 1 + 1) * ((lam : ℝ) + 2))) ^ 2 := by gcongr
        _ = _ := by ring
    nlinarith
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hhy : (h : ℝ) = y ^ 2 + 1 := by linarith
  set u := y ^ 2 + 2 with hu
  have hu0 : 0 < u := by positivity
  -- `√(2h+1) ≤ √2 y + √2/2 + 1/4`
  have h2h1 : Real.sqrt (2 * (h : ℝ) + 1) ≤ Real.sqrt 2 * y + Real.sqrt 2 / 2 + 1 / 4 := by
    rw [Real.sqrt_le_iff]; constructor
    · positivity
    · rw [hhy]; nlinarith [mul_le_mul hs1 hy1 zero_le_one hs2.le]
  have hexp : cHR * Real.sqrt (2 * (h : ℝ) + 1) ≤
      Real.sqrt 2 * Real.log 2 * lam + Real.sqrt 2 * Real.log u +
        (cHR / Real.sqrt 2 + Real.sqrt 2 * 300000) + cHR / 4 := by
    have e3 : cHR / Real.sqrt 2 = cHR * (Real.sqrt 2 / 2) := by
      field_simp; linarith [hs2sq]
    rw [e3]
    have : cHR * Real.sqrt (2 * (h : ℝ) + 1) ≤ cHR * (Real.sqrt 2 * y + Real.sqrt 2 / 2 + 1 / 4) := by
      gcongr
    have : Real.sqrt 2 * (cHR * y) ≤ Real.sqrt 2 * (lam * Real.log 2 + Real.log u + 300000) := by
      gcongr
    nlinarith
  -- the count
  have hA := sum_kPc_le_sum_pcount lam
  rw [← hhdef] at hA
  have hA' : ((∑ θ ∈ Finset.range (4 * h + 1), kPc lam θ : ℕ) : ℝ) ≤
      2 * (2 * (h : ℝ) + 1) *
        ((∑ j ∈ Finset.range (2 * h + 1), Fintype.card (Nat.Partition j) : ℕ) : ℝ) := by
    exact_mod_cast hA
  have hB := sum_pcount_le (2 * h)
  rw [show ((2 * h : ℕ) : ℝ) = 2 * (h : ℝ) by push_cast; ring] at hB
  have hKpos : 0 < polyK 1 300000 := by unfold polyK; positivity
  have hupow : u ^ (1 + Real.sqrt 2) ≤
      polyK 1 300000 ^ (1 + Real.sqrt 2) * ((lam : ℝ) + 2) ^ (2 + 2 * Real.sqrt 2) := by
    calc u ^ (1 + Real.sqrt 2) ≤ (polyK 1 300000 * ((lam : ℝ) + 2) ^ 2) ^ (1 + Real.sqrt 2) := by
          gcongr
      _ = _ := by
        rw [Real.mul_rpow hKpos.le (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        congr 2; push_cast; ring
  have hsplit : u ^ (1 + Real.sqrt 2) = u * Real.exp (Real.sqrt 2 * Real.log u) := by
    rw [Real.rpow_add hu0, Real.rpow_one, Real.rpow_def_of_pos hu0]
    ring_nf
  have h2pow : (2 : ℝ) ^ (Real.sqrt 2 * lam) = Real.exp (Real.sqrt 2 * Real.log 2 * lam) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have hKbig : 1360 ≤ polyK 1 300000 := by
    unfold polyK
    have h23 : 2 / 3 ≤ 2 / cHR := by gcongr
    have hb : (300000 : ℝ) ≤ 300000 + polyM 1 + 1 := by linarith
    have : (2 / 3) ^ 2 * (300000 : ℝ) ^ 2 ≤ (2 / cHR) ^ 2 * (300000 + polyM 1 + 1) ^ 2 := by
      gcongr
    nlinarith
  have hconst : 8000 * Real.exp (cHR / 4) / cHR ≤ 8 * polyK 1 300000 := by
    have he : Real.exp (cHR / 4) ≤ 2.72 := by
      have := Real.exp_one_lt_d9
      have : Real.exp (cHR / 4) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      linarith
    rw [div_le_iff₀ hc]
    have P := mul_le_mul hKbig hc2 (by norm_num) hKpos.le
    linarith
  have hpolyC : polyC 1 300000 = 8 * Real.exp (cHR / Real.sqrt 2 + Real.sqrt 2 * 300000) *
      (polyK 1 300000 * polyK 1 300000 ^ (1 + Real.sqrt 2)) := by
    unfold polyC
    rw [show (2 : ℝ) + Real.sqrt 2 * 1 = 1 + (1 + Real.sqrt 2) by ring, Real.rpow_add hKpos,
      Real.rpow_one]
  have hfac : 2 * (2 * (h : ℝ) + 1) ≤ 4 * u := by rw [hu]; linarith
  set E := Real.exp (cHR / Real.sqrt 2 + Real.sqrt 2 * 300000) with hE
  set L := Real.exp (Real.sqrt 2 * Real.log 2 * lam) with hL
  rw [hpolyC, h2pow]
  calc ((∑ θ ∈ Finset.range (4 * h + 1), kPc lam θ : ℕ) : ℝ)
      ≤ 2 * (2 * (h : ℝ) + 1) * (2000 / cHR * Real.exp (cHR * Real.sqrt (2 * (h : ℝ) + 1))) := by
        refine hA'.trans ?_
        gcongr
    _ ≤ 4 * u * (2000 / cHR * Real.exp (Real.sqrt 2 * Real.log 2 * lam +
          Real.sqrt 2 * Real.log u + (cHR / Real.sqrt 2 + Real.sqrt 2 * 300000) + cHR / 4)) := by
        gcongr
    _ = 8000 * Real.exp (cHR / 4) / cHR * E * L * (u * Real.exp (Real.sqrt 2 * Real.log u)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, ← hE, ← hL]
        field_simp
        ring
    _ ≤ 8 * polyK 1 300000 * E * L *
          (polyK 1 300000 ^ (1 + Real.sqrt 2) * ((lam : ℝ) + 2) ^ (2 + 2 * Real.sqrt 2)) := by
        rw [← hsplit]
        gcongr
    _ = _ := by ring

/-- `thm:sum-squares`(`it:sos-poly`), revised exponent `2 + 2√2`, explicit constant. -/
theorem thm_sum_squares_polylog2_explicit : ThmSumSquaresPolylog2Explicit := by
  intro lam hlam
  obtain ⟨F, F', hF⟩ := sumSq_identity lam
  exact ⟨_, F, F', hF, count_le_polylog2 lam hlam⟩

end RingCSP.SumSq2
