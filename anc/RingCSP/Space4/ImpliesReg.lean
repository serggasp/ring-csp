module

public import RingCSP.Space4.ImpliesRegBase
public import RingCSP.Group2.G2Width
public import RingCSP.Group2.G2WidthSum

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSP.Space2

/-- `log₂ x ≤ 2 (x - 1)` for `x ≥ 1`. -/
private theorem ImpliesReg_logb_le {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 2 * (x - 1) := by
  have hl : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_pos.2 hl).le]

/-- `1 ≤ log₂ x` for `x ≥ 2`. -/
private theorem ImpliesReg_one_le_logb (x : ℝ) (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
  exact hx

/-- `1 ≤ w(X)`: some variable has width at least `1`. -/
private theorem ImpliesReg_varWidth_ge_one (S : Shape) (hS : S.Reduced) : 1 ≤ varWidth S := by
  obtain ⟨x, _⟩ := hS.2.1 ⟨0, hS.1⟩
  unfold varWidth
  exact le_trans (RingCSP.Group2.one_le_width S hS x)
    (Finset.single_le_sum (f := fun y => S.width y) (fun y _ => RingCSP.Group2.width_nonneg S y)
      (Finset.mem_univ x))

/-- `1 ≤ L`: some constraint has width at least `1`. -/
private theorem ImpliesReg_totalWidth_ge_one (S : Shape) (hS : S.Reduced) : 1 ≤ S.totalWidth := by
  obtain ⟨x, hx⟩ := hS.2.1 ⟨0, hS.1⟩
  have h1 : 1 ≤ S.cwidth ⟨0, hS.1⟩ := by
    unfold Shape.cwidth
    exact le_trans (RingCSP.Group2.one_le_width S hS x)
      (Finset.single_le_sum (f := fun y => S.width y) (fun y _ => RingCSP.Group2.width_nonneg S y) hx)
  have h2 : S.cwidth ⟨0, hS.1⟩ ≤ S.totalWidth := by
    unfold Shape.totalWidth
    exact Finset.single_le_sum (f := fun c => S.cwidth c)
      (fun c _ => RingCSP.Group2.cwidth_nonneg S c) (Finset.mem_univ _)
  linarith

/-- If `1 ≤ t ≤ N`, `y > 0` and `y ≤ 4 t²`, then `1/2 ≤ N / √y`. -/
private theorem ImpliesReg_half_le {t N y : ℝ} (ht : 1 ≤ t) (htN : t ≤ N) (hy : 0 < y)
    (hy' : y ≤ 4 * t ^ 2) : 1 / 2 ≤ N / Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have hsq : Real.sqrt y ≤ 2 * t := by
    have h1 : Real.sqrt y ≤ Real.sqrt ((2 * t) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at h1
  rw [le_div_iff₀ hs]
  linarith

/-- The ratio form used by `cor:tensor`, `cor:genfun` and `cor:structured`: with `1 ≤ t ≤ N`
and `μ ≥ 1`, `1/2 ≤ N / √(log₂(2 + t/μ))`. -/
private theorem ImpliesReg_ratio_half {t N μ : ℝ} (ht : 1 ≤ t) (htN : t ≤ N) (hμ : 1 ≤ μ) :
    1 / 2 ≤ N / Real.sqrt (Real.logb 2 (2 + t / μ)) := by
  have hq : 0 ≤ t / μ := div_nonneg (by linarith) (by linarith)
  have hy : 0 < Real.logb 2 (2 + t / μ) := Real.logb_pos (by norm_num) (by linarith)
  have hd : t / μ ≤ t := div_le_self (by linarith) hμ
  have hy' : Real.logb 2 (2 + t / μ) ≤ 4 * t ^ 2 := by
    have h1 := ImpliesReg_logb_le (x := 2 + t / μ) (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 ht) (by linarith : (0:ℝ) ≤ t)]
  exact ImpliesReg_half_le ht htN hy hy'

/-- Translation of a register algorithm: the length of its straight-line program is at most
`T + 1`, and `2^{cX} + 1 ≤ 2^{(c+2)X}`. -/
private theorem ImpliesReg_slp {A : RAlg} {S : Shape} {c X E E' Sp : ℝ} (hc : 0 ≤ c)
    (hX : 1 / 2 ≤ X) (hE : E = c * X) (hE' : E' = (c + 2) * X)
    (h : RComputesWithin A S ((2 : ℝ) ^ E) Sp) :
    ComputesWithin (toSLPAlg A) S ((2 : ℝ) ^ E') := by
  subst hE
  subst hE'
  have h0 := computesWithin_toSLPAlg h
  unfold ComputesWithin at h0 ⊢
  exact ⟨h0.1.trans (two_rpow_add_one_le hc hX), h0.2⟩

/-- Length of the translation of a register program with bound `2^{cX}`. -/
private theorem ImpliesReg_len {Q : Type} {P : List (RInstr Q)}
    {v : (R : Type) → [CommRing R] → (Q → R) → R} {c X E E' Sp : ℝ} (hc : 0 ≤ c)
    (hX : 1 / 2 ≤ X) (hE : E = c * X) (hE' : E' = (c + 2) * X)
    (h : RProgWithin P v ((2 : ℝ) ^ E) Sp) :
    ((toOProg P).length : ℝ) ≤ (2 : ℝ) ^ E' := by
  subst hE
  subst hE'
  exact (rprogWithin_toOProg h).1.trans (two_rpow_add_one_le hc hX)

/-- The translation of a register program computes its last register, over every ring. -/
private theorem ImpliesReg_getLast (A : RAlg) (S : Shape) (R : Type) [CommRing R]
    (f : Fns S R) :
    (runSLP S R f (toSLPAlg A S)).getLast? =
      some (rrun (fun q : SQuery S => f q.1 q.2) (A S) 0) := by
  show (runSLP S R f ((toOProg (A S)).map (oToInstr S))).getLast? = _
  rw [runSLP_map_oToInstr]
  exact toOProg_last R (fun q : SQuery S => f q.1 q.2) (A S)

theorem impliesBounded : CorBoundedSpace → CorBounded := by
  rintro ⟨c, hc, a, e, A, hA⟩
  refine ⟨c + 2, by linarith, toSLPAlg A, fun r d hr hd S hS hsc hdom => ?_⟩
  have hm : (1:ℝ) ≤ S.m := by exact_mod_cast (hS.1 : 1 ≤ S.m)
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ Real.logb 2 d :=
    ImpliesReg_one_le_logb d (by exact_mod_cast hd)
  have hN : (S.m:ℝ) ≤ S.m * r * Real.logb 2 d := by
    have h1 : (S.m:ℝ) * 1 ≤ S.m * r := mul_le_mul_of_nonneg_left hr1 (by positivity)
    have h2 : (S.m:ℝ) * r * 1 ≤ S.m * r * Real.logb 2 d :=
      mul_le_mul_of_nonneg_left hd1 (by positivity)
    linarith
  have hy : 0 < Real.logb 2 (2 + S.m) := Real.logb_pos (by norm_num) (by linarith)
  have hy' : Real.logb 2 (2 + S.m) ≤ 4 * (S.m:ℝ) ^ 2 := by
    have h1 := ImpliesReg_logb_le (x := 2 + (S.m:ℝ)) (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 hm) (by linarith : (0:ℝ) ≤ S.m)]
  have hX := ImpliesReg_half_le hm hN hy hy'
  exact ImpliesReg_slp hc.le hX (by ring) (by ring) (hA r d hr hd S hS hsc hdom)

theorem impliesTensor : CorTensorSpace → CorTensor := by
  rintro ⟨c, hc, a, e, A, hA⟩
  refine ⟨c + 2, by linarith, toSLPAlg A, fun S hS _hrt => ?_⟩
  have hw : 1 ≤ varWidth S := ImpliesReg_varWidth_ge_one S hS
  have hB : 1 ≤ S.maxWidth := RingCSP.Group2.one_le_maxWidth S hS
  have hX := ImpliesReg_ratio_half hw le_rfl hB
  exact ImpliesReg_slp hc.le hX (by ring) (by ring) (hA S hS _hrt)

theorem impliesStructured : CorStructuredSpace → CorStructured := by
  rintro ⟨c, hc, a, e, A, hA⟩
  refine ⟨c + 2, by linarith, fun M => toOProg (A M), fun M d hp hd hS hdom => ?_⟩
  have hR := hA M d hp hd hS hdom
  have hp1 : (1:ℝ) ≤ Real.logb 2 M.p := ImpliesReg_one_le_logb (M.p : ℝ) (by exact_mod_cast hp)
  have hL : 1 ≤ M.S.totalWidth := ImpliesReg_totalWidth_ge_one M.S hS
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp2 : (2:ℝ) ≤ M.p := by exact_mod_cast hp
  have hp4 : (4:ℝ) ≤ (M.p:ℝ) ^ 2 := by nlinarith
  have hdp : (2:ℝ) ≤ (d:ℝ) * (M.p:ℝ) ^ 2 := by
    nlinarith [mul_le_mul hd2 hp4 (by norm_num) (by linarith)]
  have hmu : 1 ≤ Real.logb 2 ((d:ℝ) * (M.p:ℝ) ^ 2) := ImpliesReg_one_le_logb _ hdp
  have ht : 1 ≤ M.S.totalWidth * Real.logb 2 M.p := one_le_mul_of_one_le_of_one_le hL hp1
  have hX := ImpliesReg_ratio_half ht le_rfl hmu
  refine ⟨ImpliesReg_len hc.le hX (by ring) (by ring) hR, fun R _ h => ?_⟩
  show (runO R h (toOProg (A M))).getLast? = some (M.partitionFn R h)
  rw [toOProg_last R h (A M), hR.2.2 R h]

theorem impliesLarge : CorLargeConstraintsSpace → RingCSPSpecA3.CorLargeConstraints := by
  rintro ⟨C, hC, a', e, A, hA⟩
  refine ⟨C + 2, by linarith, toSLPAlg A,
    fun a c ha hc0 hc1 n hn S hS hSn hdom hsum hcard => ?_⟩
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hlog : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) (by linarith)
  have hy : 0 < c * Real.logb 2 n := mul_pos hc0 hlog
  have hy1 : c * Real.logb 2 n ≤ Real.logb 2 n := mul_le_of_le_one_left hlog.le hc1
  have hy2 : Real.logb 2 n ≤ 2 * ((n:ℝ) - 1) := ImpliesReg_logb_le hn1
  have hy' : c * Real.logb 2 n ≤ 4 * (n:ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hn1) (by linarith : (0:ℝ) ≤ n)]
  have hN : (n:ℝ) ≤ a * n := le_mul_of_one_le_left (by positivity) ha
  have hX := ImpliesReg_half_le hn1 hN hy hy'
  exact ImpliesReg_slp hC.le hX (by ring) (by ring)
    (hA a c ha hc0 hc1 n hn S hS hSn hdom hsum hcard)

theorem impliesGenfun : CorGenfunSpace → CorGenfun := by
  rintro ⟨c, hc, a, e, A, hA⟩
  refine ⟨c + 2, by linarith, toSLPAlg A, fun S hS => ?_⟩
  obtain ⟨hA1, hA2⟩ := hA S hS
  have hL : 1 ≤ S.totalWidth := ImpliesReg_totalWidth_ge_one S hS
  have hB : 1 ≤ S.maxWidth := RingCSP.Group2.one_le_maxWidth S hS
  have hX := ImpliesReg_ratio_half hL le_rfl hB
  refine ⟨ImpliesReg_slp hc.le hX (by ring) (by ring) hA1, fun s W hs hW => ?_⟩
  obtain ⟨h2, h3, h4⟩ := hA2 s W hs hW
  refine ⟨h2, h3, fun f hf P hP hrun => ?_⟩
  have hl := ImpliesReg_getLast A S (TruncRing s (genN S s W) (S.m * W))
    (fun c' y => truncMap s (genN S s W) (S.m * W) (f c' y))
  have hrun' := Option.some.inj (hl.symm.trans hrun)
  exact h4 f hf P hP hrun'

end RingCSP.Space4
