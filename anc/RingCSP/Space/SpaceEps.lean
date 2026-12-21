module

public import RingCSP.Space.RRun
public import RingCSP.Group2.G2Mono
public import RingCSP.BruteForce

@[expose] public section

namespace RingCSP.Space

open RingCSPSpec RingCSPSpecSpace

/-- Helper: the real inequality (as `UKEps_bound`, with `L` general). -/
private theorem SpaceEps_bound (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (L B : ℝ) (hL : 0 ≤ L)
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
private theorem SpaceEps_one_le_maxWidth (S : Shape) (hS : S.Reduced) : 1 ≤ S.maxWidth := by
  obtain ⟨x, hx⟩ := hS.2.1 ⟨0, hS.1⟩
  have hc0 : 1 ≤ S.cwidth ⟨0, hS.1⟩ :=
    (RingCSP.one_le_width (hS.2.2.1 x)).trans
      (Finset.single_le_sum (fun y _ => RingCSP.width_nonneg y) hx)
  have hbdd : BddAbove (Set.range S.cwidth) := (Set.finite_range _).bddAbove
  unfold Shape.maxWidth
  exact hc0.trans (le_ciSup hbdd _)

theorem spaceRcsp_of_sqrt (h : SpaceRcspSqrt) : SpaceRcsp := by
  obtain ⟨c, hc, a, d, A, hA⟩ := h
  intro ε hε
  refine ⟨(2 : ℝ) ^ (c * (2 : ℝ) ^ ((c / ε) ^ 2)),
    Real.one_le_rpow (by norm_num) (by positivity), a, d, A, ?_⟩
  intro S hS
  refine RComputesWithin.mono (hA S hS) ?_ le_rfl
  have hB := SpaceEps_one_le_maxWidth S hS
  have hL : 0 ≤ S.totalWidth := by
    unfold Shape.totalWidth Shape.cwidth
    exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun x _ => RingCSP.width_nonneg x
  exact SpaceEps_bound c ε hc hε _ _ hL (by linarith)

end RingCSP.Space
