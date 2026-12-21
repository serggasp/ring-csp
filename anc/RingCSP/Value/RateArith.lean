module

public import RingCSP.Value.VDefs
public import RingCSP.Group2.G2Mono
public import RingCSP.Group2.G2Width

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

private theorem RateArith_K_nonneg (r d : ℕ) (hd : 1 ≤ d) :
    0 ≤ (d : ℝ) ^ r * r * Real.logb 2 d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have := Real.logb_nonneg (b := 2) (by norm_num) hd1
  positivity

private theorem RateArith_vRate_eq (r d h : ℕ) :
    vRate r d h = ((d : ℝ) ^ r * r * Real.logb 2 d) * ((h : ℝ) / Real.sqrt (Real.logb 2 (2 + h))) := by
  unfold vRate; ring

/-- **V17b.** -/
theorem vRate_nonneg (r d h : ℕ) (hd : 1 ≤ d) : 0 ≤ vRate r d h := by
  rw [RateArith_vRate_eq]
  exact mul_nonneg (RateArith_K_nonneg r d hd) (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

/-- **V17b.** The emitter's bound on a shape with arities `≤ r`, domains `≤ d` and
`m ≤ d^r h` constraints. -/
theorem tsq_le (c : ℝ) (hc : 0 < c) (r d h : ℕ) (hr : 1 ≤ r) (hd : 2 ≤ d) (S : Shape)
    (hS : S.Reduced) (hcard : ∀ k, (S.scope k).card ≤ r) (hdom : ∀ x, S.dom x ≤ d)
    (hm : (S.m : ℝ) ≤ (d : ℝ) ^ r * h) : TsqU c S ≤ (2 : ℝ) ^ (c * vRate r d h) := by
  have hmpos : 0 < S.m := hS.1
  have hBone : 1 ≤ S.maxWidth := RingCSP.Group2.one_le_maxWidth S hS
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hlog : 0 ≤ Real.logb 2 (d : ℝ) := Real.logb_nonneg (by norm_num) hd1
  set X : ℝ := (r : ℝ) * Real.logb 2 d with hXdef
  have hX0 : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) hlog
  have hXk : ∀ k : Fin S.m, S.cwidth k ≤ X := fun k =>
    (RingCSP.Group2.cwidth_le_card_mul_logb S hdom k).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard k) hlog)
  have hBX : S.maxWidth ≤ X := RingCSP.Group2.maxWidth_le_of_cwidth_le S hmpos hXk
  have hL0 : 0 ≤ S.totalWidth := RingCSP.Group2.totalWidth_nonneg S
  have hLm : S.totalWidth ≤ (S.m : ℝ) * S.maxWidth := RingCSP.Group2.totalWidth_le_m_mul_maxWidth S
  have hBpos : 0 < S.maxWidth := by linarith
  have h1 : RingCSP.Group2.rate S.totalWidth S.maxWidth
      ≤ RingCSP.Group2.rate ((S.m : ℝ) * S.maxWidth) S.maxWidth :=
    RingCSP.Group2.rate_mono_L hL0 hLm hBpos
  rw [RingCSP.Group2.rate_mul_self _ hBpos.ne'] at h1
  unfold RingCSP.Group2.rate at h1
  have hden : 0 ≤ Real.sqrt (Real.logb 2 (2 + (S.m : ℝ))) := Real.sqrt_nonneg _
  have h2 : (S.m : ℝ) * S.maxWidth / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ)))
      ≤ (S.m : ℝ) * X / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ))) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBX (Nat.cast_nonneg _)) hden
  -- monotonicity in m
  set M : ℝ := (d : ℝ) ^ r * h with hMdef
  have hdr : (1 : ℝ) ≤ (d : ℝ) ^ r := one_le_pow₀ hd1
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hMh : (h : ℝ) ≤ M := by rw [hMdef]; nlinarith
  have h3 : RingCSP.Group2.rate (S.m : ℝ) 1 ≤ RingCSP.Group2.rate M 1 :=
    RingCSP.Group2.rate_mono_L (Nat.cast_nonneg _) hm one_pos
  unfold RingCSP.Group2.rate at h3
  simp only [div_one] at h3
  have hsh : 0 < Real.sqrt (Real.logb 2 (2 + (h : ℝ))) :=
    Real.sqrt_pos.mpr (by linarith [RingCSP.Group2.one_le_logb_two_add hh0])
  have h4 : M / Real.sqrt (Real.logb 2 (2 + M)) ≤ M / Real.sqrt (Real.logb 2 (2 + (h : ℝ))) := by
    apply div_le_div_of_nonneg_left (by linarith) hsh
    apply Real.sqrt_le_sqrt
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have h5 : (S.m : ℝ) * X / Real.sqrt (Real.logb 2 (2 + (S.m : ℝ)))
      ≤ M * X / Real.sqrt (Real.logb 2 (2 + (h : ℝ))) := by
    rw [mul_div_right_comm, mul_div_right_comm M]
    exact mul_le_mul_of_nonneg_right (h3.trans h4) hX0
  have hV : vRate r d h = M * X / Real.sqrt (Real.logb 2 (2 + (h : ℝ))) := by
    unfold vRate; rw [hMdef, hXdef]; ring
  have hexp : c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))
      ≤ c * vRate r d h := by
    rw [mul_div_assoc, hV]
    exact mul_le_mul_of_nonneg_left ((h1.trans h2).trans h5) hc.le
  unfold TsqU
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- `t ≤ 12 e^{t/12}`, so `t^6 ≤ 12^6 e^{t/2} ≤ 12^6 2^t`. -/
private theorem RateArith_pow6_le {t : ℝ} (ht : 0 ≤ t) : t ^ 6 ≤ 12 ^ 6 * (2 : ℝ) ^ t := by
  have h1 : t ≤ 12 * Real.exp (t / 12) := by
    have := Real.add_one_le_exp (t / 12); linarith
  have h2 : t ^ 6 ≤ (12 * Real.exp (t / 12)) ^ 6 := pow_le_pow_left₀ ht h1 6
  have h3 : (12 * Real.exp (t / 12)) ^ 6 = 12 ^ 6 * Real.exp (t / 2) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have h4 : Real.exp (t / 2) ≤ (2 : ℝ) ^ t := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have := Real.log_two_gt_d9
    nlinarith
  rw [h3] at h2
  linarith [mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 12 ^ 6)]

/-- `h ≤ 4 s²` for `s = h / √log₂(2+h)`, `h ≥ 1`. -/
private theorem RateArith_h_le {h : ℝ} (hh : 1 ≤ h) :
    h ≤ 4 * (h / Real.sqrt (Real.logb 2 (2 + h))) ^ 2 := by
  have hl1 := RingCSP.Group2.one_le_logb_two_add (show 0 ≤ h by linarith)
  have hlpos : 0 < Real.logb 2 (2 + h) := by linarith
  rw [div_pow, Real.sq_sqrt hlpos.le]
  have hlb : Real.logb 2 (2 + h) ≤ 4 * h := by
    unfold Real.logb
    have hlog2 := Real.log_two_gt_d9
    have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + h by linarith)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ hlpos]
  nlinarith

/-- **V17b.** Polynomials in `h` are below `C 2^{vRate}`. -/
theorem poly_le_rate (r d : ℕ) (hr : 1 ≤ r) (hd : 2 ≤ d) (A : ℕ) : ∃ C : ℕ, 1 ≤ C ∧
    ∀ h : ℕ, 1 ≤ h → ((A * h ^ 3 : ℕ) : ℝ) ≤ C * (2 : ℝ) ^ vRate r d h := by
  refine ⟨A * 64 * 12 ^ 6 + 1, by omega, fun h hh => ?_⟩
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set s : ℝ := (h : ℝ) / Real.sqrt (Real.logb 2 (2 + h)) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : 1 ≤ (d : ℝ) ^ r * r * Real.logb 2 d := by
    have hdr : (1 : ℝ) ≤ (d : ℝ) ^ r := one_le_pow₀ (by linarith)
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hlg : 1 ≤ Real.logb 2 (d : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hd1
    have : (1 : ℝ) ≤ (d : ℝ) ^ r * r := by nlinarith
    nlinarith
  have hsV : s ≤ vRate r d h := by
    rw [RateArith_vRate_eq, ← hs]; nlinarith
  have hpow : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ vRate r d h :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hsV
  have hh4 : (h : ℝ) ≤ 4 * s ^ 2 := RateArith_h_le hh1
  have hh3 : (h : ℝ) ^ 3 ≤ 64 * s ^ 6 := by
    calc (h : ℝ) ^ 3 ≤ (4 * s ^ 2) ^ 3 := pow_le_pow_left₀ (by linarith) hh4 3
      _ = 64 * s ^ 6 := by ring
  have h6 := RateArith_pow6_le hs0
  have h2pos : 0 < (2 : ℝ) ^ vRate r d h := by positivity
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  push_cast
  have : (h : ℝ) ^ 3 ≤ 64 * 12 ^ 6 * (2 : ℝ) ^ vRate r d h := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hA0]

end RingCSP.Value
