module

public import RingCSP.Unif.UKMono
public import RingCSP.Unif.UKSqrt
public import RingCSP.BruteForce
public import RingCSP.Group2.G2Mono

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSP.Rcsp Groundwork

/-- Helper: the real inequality. -/
private theorem UKEps_bound (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (L B : ℝ) (hL : 0 ≤ L)
    (hB : 0 < B) :
    (2 : ℝ) ^ (c * L / Real.sqrt (Real.logb 2 (2 + L / B))) ≤
      ((2 : ℝ) ^ (c * (2 : ℝ) ^ ((c / ε) ^ 2))) ^ B * (2 : ℝ) ^ (ε * L) := by
  set x := Real.logb 2 (2 + L / B) with hx
  have hx1 : 1 ≤ x := RingCSP.Group2.one_le_logb_two_add (div_nonneg hL hB.le)
  have hsx1 : 1 ≤ Real.sqrt x := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hx1
  have hsx0 : 0 < Real.sqrt x := by linarith
  set N := (2 : ℝ) ^ ((c / ε) ^ 2) with hN
  have hCB1 : 1 ≤ ((2 : ℝ) ^ (c * N)) ^ B := by
    apply Real.one_le_rpow _ hB.le
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hE1 : 1 ≤ (2 : ℝ) ^ (ε * L) := Real.one_le_rpow (by norm_num) (by positivity)
  have hcL : 0 ≤ c * L := mul_nonneg hc.le hL
  by_cases hK : (c / ε) ^ 2 ≤ x
  · have hs : c / ε ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (div_pos hc hε).le]; exact Real.sqrt_le_sqrt hK
    have hle : c * L / Real.sqrt x ≤ ε * L := by
      rw [div_le_iff₀ hsx0]
      have : c ≤ ε * Real.sqrt x := by rwa [div_le_iff₀' hε] at hs
      nlinarith
    calc (2 : ℝ) ^ (c * L / Real.sqrt x) ≤ (2 : ℝ) ^ (ε * L) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = 1 * (2 : ℝ) ^ (ε * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCB1 (by positivity)
  · rw [not_le] at hK
    have hlt : 2 + L / B < N := by
      rw [hx, Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)] at hK
      exact hK
    have hLN : L ≤ N * B := by
      have : L / B ≤ N := by linarith
      rwa [div_le_iff₀ hB] at this
    have hle : c * L / Real.sqrt x ≤ c * N * B := by
      calc c * L / Real.sqrt x ≤ c * L := div_le_self hcL hsx1
        _ ≤ c * (N * B) := mul_le_mul_of_nonneg_left hLN hc.le
        _ = c * N * B := by ring
    calc (2 : ℝ) ^ (c * L / Real.sqrt x) ≤ (2 : ℝ) ^ (c * N * B) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = ((2 : ℝ) ^ (c * N)) ^ B := by rw [← Real.rpow_mul (by norm_num)]
      _ = ((2 : ℝ) ^ (c * N)) ^ B * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE1 (by positivity)

/-- Helper: `B ≥ 1` for reduced shapes. -/
private theorem UKEps_one_le_maxWidth (S : Shape) (hS : S.Reduced) : 1 ≤ S.maxWidth := by
  obtain ⟨x, hx⟩ := hS.2.1 ⟨0, hS.1⟩
  have hc0 : 1 ≤ S.cwidth ⟨0, hS.1⟩ :=
    (RingCSP.one_le_width (hS.2.2.1 x)).trans
      (Finset.single_le_sum (fun y _ => RingCSP.width_nonneg y) hx)
  have hbdd : BddAbove (Set.range S.cwidth) := (Set.finite_range _).bddAbove
  unfold Shape.maxWidth
  exact hc0.trans (le_ciSup hbdd _)

/-- **K05.** -/
theorem thmRcspU : ThmRcspU := by
  obtain ⟨c, hc, e, h⟩ := thmRcspSqrtU
  refine ⟨e, fun ε hε => ⟨(2 : ℝ) ^ (c * (2 : ℝ) ^ ((c / ε) ^ 2)),
    Real.one_le_rpow (by norm_num) (by positivity), ?_⟩⟩
  refine uniform_mono h ?_
  intro i S hS _
  refine ⟨(), trivial, ?_⟩
  have hB := UKEps_one_le_maxWidth S hS
  have hL : (S.m : ℝ) ≤ S.totalWidth := RingCSP.m_le_totalWidth hS
  exact UKEps_bound c ε hc hε _ _ (le_trans (Nat.cast_nonneg _) hL) (by linarith)

end RingCSP.Unif
