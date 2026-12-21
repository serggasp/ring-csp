module

public import RingCSP.SpecSpaceLogW2

@[expose] public section

namespace RingCSP.SpaceLogW2

open RingCSPSpecWRate RingCSPSpecSpaceLogW

/-- Helper (A1): `logb 2 y ≥ 2` for `y ≥ 4`. -/
theorem KScale_two_le_logb {y : ℝ} (hy : 4 ≤ y) : 2 ≤ Real.logb 2 y := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_two]
  nlinarith

/-- Helper (A1): `logb 2 y ≥ 1` for `y ≥ 2`. -/
theorem KScale_one_le_logb {y : ℝ} (hy : 2 ≤ y) : 1 ≤ Real.logb 2 y := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
  exact hy

/-- Helper (A1): `n q W + 2 ≤ (n W + 2)^q` for `q ≥ 1`, in `ℕ`. -/
theorem KScale_nat_bound (n W q : ℕ) (hq : 1 ≤ q) : n * q * W + 2 ≤ (n * W + 2) ^ q := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have h2 : 2 ≤ n * W + 2 := by omega
  have h3 : p + 1 ≤ 2 ^ p := Nat.lt_two_pow_self
  have h4 : 2 ^ p ≤ (n * W + 2) ^ p := Nat.pow_le_pow_left h2 p
  calc n * (p + 1) * W + 2 ≤ (p + 1) * (n * W + 2) := by nlinarith
    _ ≤ (n * W + 2) ^ p * (n * W + 2) := Nat.mul_le_mul_right _ (h3.trans h4)
    _ = (n * W + 2) ^ (p + 1) := (pow_succ _ _).symm

/-- Helper (A1): the `log log` factor under `n ↦ nq`, with `K = 1 + log₂(1 + log₂ q)`. -/
theorem KScale_loglog (n q : ℕ) (hq : 1 ≤ q) :
    Real.logb 2 (Real.logb 2 ((n : ℝ) * q + 4)) ≤
      (1 + Real.logb 2 (1 + Real.logb 2 (q : ℝ))) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hQ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hnq : (0 : ℝ) ≤ (n : ℝ) * q := by positivity
  have hb : 0 ≤ Real.logb 2 (q : ℝ) := Real.logb_nonneg (by norm_num) hQ
  have hM : 0 ≤ Real.logb 2 (1 + Real.logb 2 (q : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hx : 4 ≤ (n : ℝ) * q + 4 := by linarith
  have hy : 4 ≤ (n : ℝ) + 4 := by linarith
  have hℓ : 2 ≤ Real.logb 2 ((n : ℝ) + 4) := KScale_two_le_logb hy
  have hL1 : 1 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) := KScale_one_le_logb hℓ
  have hqpos : (0 : ℝ) < q := by linarith
  have h1 : Real.logb 2 ((n : ℝ) * q + 4) ≤ Real.logb 2 (q : ℝ) + Real.logb 2 ((n : ℝ) + 4) := by
    rw [← Real.logb_mul hqpos.ne' (by linarith : (0 : ℝ) < (n : ℝ) + 4).ne']
    exact (Real.logb_le_logb (by norm_num) (by linarith) (mul_pos hqpos (by linarith))).2
      (by nlinarith)
  have h2 : Real.logb 2 ((n : ℝ) * q + 4) ≤
      Real.logb 2 ((n : ℝ) + 4) * (1 + Real.logb 2 (q : ℝ)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 (show (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) by linarith)) hb]
  have h3 : Real.logb 2 (Real.logb 2 ((n : ℝ) * q + 4)) ≤
      Real.logb 2 (Real.logb 2 ((n : ℝ) + 4) * (1 + Real.logb 2 (q : ℝ))) :=
    (Real.logb_le_logb (by norm_num) (by linarith [KScale_two_le_logb hx])
      (mul_pos (by linarith) (by linarith))).2 h2
  have h4 : Real.logb 2 (Real.logb 2 ((n : ℝ) + 4) * (1 + Real.logb 2 (q : ℝ))) =
      Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) + Real.logb 2 (1 + Real.logb 2 (q : ℝ)) :=
    Real.logb_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith))
  nlinarith [mul_nonneg hM (sub_nonneg.2 hL1)]

/-- **A1.** `linBound` grows with `c`. -/
theorem linBound_mono_c {c c' : ℝ} (hcc : c ≤ c') (n s W : ℕ) :
    linBound c n s W ≤ linBound c' n s W := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hnW : (0 : ℝ) ≤ (n : ℝ) * W := by positivity
  have hℓ : 2 ≤ Real.logb 2 ((n : ℝ) + 4) := KScale_two_le_logb (by linarith)
  have hL : 0 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  unfold linBound
  apply mul_le_mul
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (by positivity)) hL
  · apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    exact mul_le_mul_of_nonneg_right hcc (Nat.cast_nonneg s)
  · positivity
  · positivity

/-- **A1.** `logSpace` grows with `c ≥ 1`. -/
theorem logSpace_mono_c {c c' : ℝ} (hc : 1 ≤ c) (hcc : c ≤ c') (n s W : ℕ) :
    logSpace c n s W ≤ logSpace c' n s W := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hnW : (0 : ℝ) ≤ (n : ℝ) * W := by positivity
  have hlog : 0 ≤ Real.logb 2 ((n : ℝ) * W + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hB : 1 ≤ (n : ℝ) + s * Real.logb 2 ((n : ℝ) * W + 2) + 2 := by
    nlinarith [mul_nonneg hs hlog]
  have hB0 : 0 ≤ (n : ℝ) + s * Real.logb 2 ((n : ℝ) * W + 2) + 2 := by linarith
  have h1 := Real.rpow_le_rpow_of_exponent_le hB hcc
  unfold logSpace
  calc c * ((n : ℝ) + s * Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c
      ≤ c * ((n : ℝ) + s * Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c' :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ c' * ((n : ℝ) + s * Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c' :=
        mul_le_mul_of_nonneg_right hcc (Real.rpow_nonneg hB0 _)

/-- **A1.** `nq` variables cost a constant factor in the constant. -/
theorem linBound_scale (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℝ, 0 ≤ c → ∀ n W : ℕ, linBound c (n * q) 1 W ≤ linBound (C * c) n 1 W := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 1 + Real.logb 2 (1 + Real.logb 2 (q : ℝ)) := ⟨_, rfl⟩
  have hQ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hb : 0 ≤ Real.logb 2 (q : ℝ) := Real.logb_nonneg (by norm_num) hQ
  have hM : 0 ≤ Real.logb 2 (1 + Real.logb 2 (q : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hK1 : 1 ≤ K := by rw [hKdef]; linarith
  have hK0 : 0 ≤ K := by linarith
  have hq0 : (0 : ℝ) ≤ q := by linarith
  refine ⟨(q : ℝ) * K + q, by nlinarith [mul_nonneg hq0 hK0], ?_⟩
  intro c hc n W
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hnq : (0 : ℝ) ≤ (n : ℝ) * q := by positivity
  have hnW : (0 : ℝ) ≤ (n : ℝ) * W := by positivity
  have hℓ : 2 ≤ Real.logb 2 ((n : ℝ) + 4) := KScale_two_le_logb (by linarith)
  have hℓq : 2 ≤ Real.logb 2 ((n : ℝ) * q + 4) := KScale_two_le_logb (by linarith)
  have hL : Real.logb 2 (Real.logb 2 ((n : ℝ) * q + 4)) ≤
      K * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) := by
    rw [hKdef]; exact KScale_loglog n q hq
  have hLn : 0 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hLq : 0 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) * q + 4)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hsq : Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) ≤
      Real.sqrt (Real.logb 2 ((n : ℝ) * q + 4)) := by
    apply Real.sqrt_le_sqrt
    exact (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).2
      (by nlinarith [mul_nonneg hn (sub_nonneg.2 hQ)])
  have hsp : 0 < Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := Real.sqrt_pos.2 (by linarith)
  have hspq : 0 < Real.sqrt (Real.logb 2 ((n : ℝ) * q + 4)) := Real.sqrt_pos.2 (by linarith)
  have hnq1 : (n : ℝ) * q + 1 ≤ q * ((n : ℝ) + 1) := by nlinarith
  have hT1 : 0 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) * q + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) * q + 4)) :=
    div_nonneg hLq (Real.sqrt_nonneg _)
  have e1 : Real.logb 2 (Real.logb 2 ((n : ℝ) * q + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) * q + 4)) ≤
      K * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) / Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := by
    rw [div_le_div_iff₀ hspq hsp]
    exact mul_le_mul hL hsq hsp.le (mul_nonneg hK0 hLn)
  have hS : 0 ≤ c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) :=
    div_nonneg (mul_nonneg (mul_nonneg hc (by positivity)) hLn) (Real.sqrt_nonneg _)
  have hexp : c * ((n : ℝ) * q + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) * q + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) * q + 4)) ≤
      ((q : ℝ) * K + q) * c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := by
    calc c * ((n : ℝ) * q + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) * q + 4)) /
          Real.sqrt (Real.logb 2 ((n : ℝ) * q + 4))
        = c * ((n : ℝ) * q + 1) *
            (Real.logb 2 (Real.logb 2 ((n : ℝ) * q + 4)) /
              Real.sqrt (Real.logb 2 ((n : ℝ) * q + 4))) := by ring
      _ ≤ c * ((q : ℝ) * ((n : ℝ) + 1)) *
            (K * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
              Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnq1 hc) e1 hT1 (mul_nonneg hc (by positivity))
      _ = (q : ℝ) * K * (c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
            Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) := by ring
      _ ≤ ((q : ℝ) * K + q) * (c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
            Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) := by
          nlinarith [mul_nonneg hq0 hS]
      _ = ((q : ℝ) * K + q) * c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
            Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := by ring
  unfold linBound
  simp only [Nat.cast_mul, Nat.cast_one, mul_one]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  · have hA : (n : ℝ) * q * W + 2 ≤ ((n : ℝ) * W + 2) ^ ((q : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast KScale_nat_bound n W q hq
    calc ((n : ℝ) * q * W + 2) ^ c
        ≤ (((n : ℝ) * W + 2) ^ ((q : ℕ) : ℝ)) ^ c :=
          Real.rpow_le_rpow (by positivity) hA hc
      _ = ((n : ℝ) * W + 2) ^ (((q : ℕ) : ℝ) * c) := by
          rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) * W + 2)]
      _ ≤ ((n : ℝ) * W + 2) ^ (((q : ℝ) * K + q) * c) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [mul_nonneg (mul_nonneg hq0 hK0) hc])

/-- **A1.** The same for the space bound. -/
theorem logSpace_scale (q : ℕ) (hq : 1 ≤ q) (c : ℝ) (hc : 1 ≤ c) :
    ∃ c' : ℝ, c ≤ c' ∧ ∀ n W : ℕ, logSpace c (n * q) 1 W ≤ logSpace c' n 1 W := by
  have hQ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hLq : 0 ≤ Real.logb 2 (q : ℝ) := Real.logb_nonneg (by norm_num) hQ
  have hD : 1 ≤ (q : ℝ) + Real.logb 2 (q : ℝ) := by linarith
  have hDc : 1 ≤ ((q : ℝ) + Real.logb 2 (q : ℝ)) ^ c := Real.one_le_rpow hD (by linarith)
  have hc' : c ≤ c * ((q : ℝ) + Real.logb 2 (q : ℝ)) ^ c :=
    le_mul_of_one_le_right (by linarith) hDc
  refine ⟨c * ((q : ℝ) + Real.logb 2 (q : ℝ)) ^ c, hc', ?_⟩
  intro n W
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hnW : (0 : ℝ) ≤ (n : ℝ) * W := by positivity
  have hnq0 : (0 : ℝ) ≤ (n : ℝ) * q := by positivity
  have hLw : 0 ≤ Real.logb 2 ((n : ℝ) * W + 2) := Real.logb_nonneg (by norm_num) (by linarith)
  have hLnq : 0 ≤ Real.logb 2 ((n : ℝ) * q * W + 2) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hsub : Real.logb 2 ((n : ℝ) * q * W + 2) ≤
      Real.logb 2 (q : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) := by
    rw [← Real.logb_mul (by linarith : (0 : ℝ) < q).ne' (by linarith : (0 : ℝ) < (n : ℝ) * W + 2).ne']
    exact (Real.logb_le_logb (by norm_num) (by nlinarith)
      (mul_pos (by linarith) (by linarith))).2 (by nlinarith)
  have hAB : (n : ℝ) * q + Real.logb 2 ((n : ℝ) * q * W + 2) + 2 ≤
      ((q : ℝ) + Real.logb 2 (q : ℝ)) * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hQ) hLw, mul_nonneg hLq hn, mul_nonneg hLq hLw]
  have hA0 : 0 ≤ (n : ℝ) * q + Real.logb 2 ((n : ℝ) * q * W + 2) + 2 := by linarith
  have hB1 : 1 ≤ (n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2 := by linarith
  have hD0 : 0 ≤ (q : ℝ) + Real.logb 2 (q : ℝ) := by linarith
  have hB0 : 0 ≤ (n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2 := by linarith
  unfold logSpace
  simp only [Nat.cast_mul, Nat.cast_one, one_mul]
  calc c * ((n : ℝ) * q +Real.logb 2 ((n : ℝ) * q * W + 2) + 2) ^ c
      ≤ c * (((q : ℝ) + Real.logb 2 (q : ℝ)) *
          ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2)) ^ c :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA0 hAB (by linarith)) (by linarith)
    _ = c * (((q : ℝ) + Real.logb 2 (q : ℝ)) ^ c *
          ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c) := by
        rw [Real.mul_rpow hD0 hB0]
    _ = (c * ((q : ℝ) + Real.logb 2 (q : ℝ)) ^ c) *
          ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c := by ring
    _ ≤ (c * ((q : ℝ) + Real.logb 2 (q : ℝ)) ^ c) *
          ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^
            (c * ((q : ℝ) + Real.logb 2 (q : ℝ)) ^ c) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB1 hc')
          (mul_nonneg (by linarith) (Real.rpow_nonneg hD0 _))

end RingCSP.SpaceLogW2
