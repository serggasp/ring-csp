module

public import RingCSP.SpecSpaceLogW2

@[expose] public section

namespace RingCSP.SpaceLogW2

open RingCSPSpecSpaceLogW2

theorem GArith_logb_ge_one {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
  exact hx

theorem GArith_sq_rpow {X : ℝ} (hX : 0 ≤ X) (c : ℝ) : (X ^ 2) ^ c = X ^ (2 * c) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
  norm_num

theorem GArith_two_pow_ge (m : ℕ) : (m : ℝ) + 2 ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [pow_succ]
    push_cast
    linarith

theorem GArith_succ_le_two_pow (m : ℕ) : (m : ℝ) + 1 ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [pow_succ]
    push_cast
    linarith

/-- **A2.** `gBound` grows with `c`. -/
theorem gBound_mono_c {c c' : ℝ} (hcc : c ≤ c') (m W : ℕ) : gBound c m W ≤ gBound c' m W := by
  unfold gBound
  have hX : (0 : ℝ) ≤ (m : ℝ) / Real.sqrt (Real.logb 2 (2 + m)) := by positivity
  have hY : (1 : ℝ) ≤ (m : ℝ) + W + 2 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    linarith
  have h1 : (2 : ℝ) ^ (c * m / Real.sqrt (Real.logb 2 (2 + m))) ≤
      (2 : ℝ) ^ (c' * m / Real.sqrt (Real.logb 2 (2 + m))) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hcc hX
  have h2 : ((m : ℝ) + W + 2) ^ c ≤ ((m : ℝ) + W + 2) ^ c' :=
    Real.rpow_le_rpow_of_exponent_le hY hcc
  exact mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _) (by positivity)

/-- **A2.** `gSpaceB` grows with `c ≥ 1`. -/
theorem gSpaceB_mono_c {c c' : ℝ} (hc : 1 ≤ c) (hcc : c ≤ c') (m W : ℕ) :
    gSpaceB c m W ≤ gSpaceB c' m W := by
  unfold gSpaceB
  have hc' : 1 ≤ c' := le_trans hc hcc
  have h0 : (0 : ℝ) ≤ c := by linarith
  have h0' : (0 : ℝ) ≤ c' := by linarith
  have hM : (1 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hL : (1 : ℝ) ≤ Real.logb 2 ((W : ℝ) + 2) :=
    GArith_logb_ge_one (by have : (0 : ℝ) ≤ W := Nat.cast_nonneg W; linarith)
  have hA : ((m : ℝ) + 1) ^ c ≤ ((m : ℝ) + 1) ^ c' := Real.rpow_le_rpow_of_exponent_le hM hcc
  have hB : (Real.logb 2 ((W : ℝ) + 2)) ^ c ≤ (Real.logb 2 ((W : ℝ) + 2)) ^ c' :=
    Real.rpow_le_rpow_of_exponent_le hL hcc
  have hA0 : 0 ≤ ((m : ℝ) + 1) ^ c := Real.rpow_nonneg (by linarith) _
  have hB0 : 0 ≤ (Real.logb 2 ((W : ℝ) + 2)) ^ c := Real.rpow_nonneg (by linarith) _
  have hA' : 0 ≤ ((m : ℝ) + 1) ^ c' := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul (mul_le_mul hcc hA hA0 h0') hB hB0 (mul_nonneg h0' hA')

/-- **A2.** The time bound of `cor:genfun` for an encoding with `m ≤ L ≤ a m`, `B ≤ b` and cost
bound `W' ≤ a (m+1) W` is a (G) bound in `m`. -/
theorem gRow_time (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℝ, 0 ≤ c → ∀ (L B : ℝ) (m W W' : ℕ), 1 ≤ m → 1 ≤ W →
      (m : ℝ) ≤ L → L ≤ a * m → 0 < B → B ≤ b → (W' : ℝ) ≤ a * ((m : ℝ) + 1) * W →
      (2 : ℝ) ^ (c * L / Real.sqrt (Real.logb 2 (2 + L / B))) * (L + W' + 2) ^ c ≤
        gBound (C * c) m W := by
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hb0 : 0 ≤ Real.logb 2 b := Real.logb_nonneg (by norm_num) hb
  have hr : 0 ≤ Real.sqrt (1 + Real.logb 2 b) := Real.sqrt_nonneg _
  have hl4 : 0 ≤ Real.logb 2 (4 * a) := Real.logb_nonneg (by norm_num) (by linarith)
  have hK : 0 ≤ a * Real.sqrt (1 + Real.logb 2 b) := mul_nonneg ha0 hr
  refine ⟨a * Real.sqrt (1 + Real.logb 2 b) + 2 * Real.logb 2 (4 * a) + 2, by linarith, ?_⟩
  intro c hc L B m W W' hm hW hmL hLa hB0 hBb hW'
  unfold gBound
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have hW0 : (0 : ℝ) ≤ W := by linarith
  have hW'0 : (0 : ℝ) ≤ W' := Nat.cast_nonneg W'
  have hL0 : 0 ≤ L := by linarith
  have hLB0 : 0 ≤ L / B := div_nonneg hL0 hB0.le
  have hpos : (0 : ℝ) < 2 + L / B := by linarith
  have hpos_m : (0 : ℝ) < 2 + m := by linarith
  -- the exponent of the first factor: `log₂(2 + m) ≤ (1 + log₂ b) log₂(2 + L/B)`
  have hL'B : L ≤ b * (L / B) := by
    rw [← mul_div_assoc, le_div_iff₀ hB0]
    nlinarith
  have hbL : (m : ℝ) ≤ b * (L / B) := by linarith
  have hℓL : 1 ≤ Real.logb 2 (2 + L / B) := GArith_logb_ge_one (by linarith)
  have hℓm : 1 ≤ Real.logb 2 (2 + m) := GArith_logb_ge_one (by linarith)
  have hkey : Real.logb 2 (2 + m) ≤ (1 + Real.logb 2 b) * Real.logb 2 (2 + L / B) := by
    have h2 : (2 + m : ℝ) ≤ b * (2 + L / B) := by
      rw [mul_add]
      linarith
    have h3 : Real.logb 2 (2 + m) ≤ Real.logb 2 (b * (2 + L / B)) :=
      (Real.logb_le_logb (by norm_num) hpos_m (mul_pos (by linarith) hpos)).mpr h2
    rw [Real.logb_mul (by linarith : (0 : ℝ) < b).ne' hpos.ne'] at h3
    nlinarith [mul_le_mul_of_nonneg_left hℓL hb0]
  have hsq : Real.sqrt (Real.logb 2 (2 + m)) ≤
      Real.sqrt (1 + Real.logb 2 b) * Real.sqrt (Real.logb 2 (2 + L / B)) := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt hkey
  have hs : 0 < Real.sqrt (Real.logb 2 (2 + L / B)) := Real.sqrt_pos.mpr (by linarith)
  have ht : 0 < Real.sqrt (Real.logb 2 (2 + m)) := Real.sqrt_pos.mpr (by linarith)
  have hLs : L / Real.sqrt (Real.logb 2 (2 + L / B)) ≤
      a * Real.sqrt (1 + Real.logb 2 b) * m / Real.sqrt (Real.logb 2 (2 + m)) := by
    rw [div_le_div_iff₀ hs ht]
    have h4 : L * Real.sqrt (Real.logb 2 (2 + m)) ≤ (a * m) * Real.sqrt (Real.logb 2 (2 + m)) :=
      mul_le_mul_of_nonneg_right hLa ht.le
    have h5 : (a * m) * Real.sqrt (Real.logb 2 (2 + m)) ≤
        (a * m) * (Real.sqrt (1 + Real.logb 2 b) * Real.sqrt (Real.logb 2 (2 + L / B))) :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg ha0 hm0)
    nlinarith [h4, h5]
  -- the factor `m / √log₂(2+m) ≥ 1/2`
  have hℓm_le : Real.logb 2 (2 + m) ≤ m + 1 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hpos_m]
    rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    linarith [GArith_two_pow_ge m]
  have ht2 : Real.sqrt (Real.logb 2 (2 + m)) ≤ 2 * m := by
    calc Real.sqrt (Real.logb 2 (2 + m)) ≤ Real.sqrt ((2 * m) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * m := Real.sqrt_sq (by linarith)
  have hmt : 1 / 2 ≤ (m : ℝ) / Real.sqrt (Real.logb 2 (2 + m)) := by
    rw [le_div_iff₀ ht]
    linarith
  -- the second factor: `L + W' + 2 ≤ 4 a X²` with `X = m + W + 2`
  have hX1 : (1 : ℝ) ≤ (m : ℝ) + W + 2 := by linarith
  have hXsq1 : (m : ℝ) ≤ ((m : ℝ) + W + 2) ^ 2 := by nlinarith
  have hX21 : (1 : ℝ) ≤ ((m : ℝ) + W + 2) ^ 2 := by nlinarith
  have hmW : ((m : ℝ) + 1) * W ≤ ((m : ℝ) + W + 2) * ((m : ℝ) + W + 2) :=
    mul_le_mul (by linarith) (by linarith) hW0 (by linarith)
  have hW'X : (W' : ℝ) ≤ a * (((m : ℝ) + W + 2) * ((m : ℝ) + W + 2)) := by
    calc (W' : ℝ) ≤ a * ((m : ℝ) + 1) * W := hW'
      _ = a * (((m : ℝ) + 1) * W) := mul_assoc _ _ _
      _ ≤ a * (((m : ℝ) + W + 2) * ((m : ℝ) + W + 2)) := mul_le_mul_of_nonneg_left hmW ha0
  have hLX : L ≤ a * ((m : ℝ) + W + 2) ^ 2 :=
    le_trans hLa (mul_le_mul_of_nonneg_left hXsq1 ha0)
  have ha1X : 1 ≤ a * ((m : ℝ) + W + 2) ^ 2 := one_le_mul_of_one_le_of_one_le ha hX21
  have hX2 : L + W' + 2 ≤ 4 * a * ((m : ℝ) + W + 2) ^ 2 := by
    linarith [hLX, hW'X, ha1X]
  have hA4 : (L + W' + 2) ^ c ≤ (4 * a) ^ c * ((m : ℝ) + W + 2) ^ (2 * c) := by
    calc (L + W' + 2) ^ c ≤ (4 * a * ((m : ℝ) + W + 2) ^ 2) ^ c :=
          Real.rpow_le_rpow (by linarith) hX2 hc
      _ = (4 * a) ^ c * (((m : ℝ) + W + 2) ^ 2) ^ c :=
          Real.mul_rpow (by linarith) (by positivity)
      _ = (4 * a) ^ c * ((m : ℝ) + W + 2) ^ (2 * c) := by
          rw [GArith_sq_rpow (by linarith) c]
  -- `(4a)^c = 2^(log₂(4a) c)`
  have h4a : (4 * a) ^ c = (2 : ℝ) ^ (Real.logb 2 (4 * a) * c) := by
    conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      (by linarith : (0 : ℝ) < 4 * a)]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  -- the exponent of the first factor
  have hfac1 : (2 : ℝ) ^ (c * L / Real.sqrt (Real.logb 2 (2 + L / B))) ≤
      (2 : ℝ) ^ (c * (a * Real.sqrt (1 + Real.logb 2 b)) * m / Real.sqrt (Real.logb 2 (2 + m))) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_div_assoc, show c * (a * Real.sqrt (1 + Real.logb 2 b)) * m /
      Real.sqrt (Real.logb 2 (2 + m)) = c * (a * Real.sqrt (1 + Real.logb 2 b) * m /
      Real.sqrt (Real.logb 2 (2 + m))) by ring]
    exact mul_le_mul_of_nonneg_left hLs hc
  have hexp : c * (a * Real.sqrt (1 + Real.logb 2 b)) * m / Real.sqrt (Real.logb 2 (2 + m)) +
      Real.logb 2 (4 * a) * c ≤
      c * (a * Real.sqrt (1 + Real.logb 2 b)) * m / Real.sqrt (Real.logb 2 (2 + m)) +
      (2 * Real.logb 2 (4 * a) + 2) * c * m / Real.sqrt (Real.logb 2 (2 + m)) := by
    have hpc : 0 ≤ (2 * Real.logb 2 (4 * a) + 2) * c := mul_nonneg (by linarith) hc
    have hq : (2 * Real.logb 2 (4 * a) + 2) * c * m / Real.sqrt (Real.logb 2 (2 + m)) =
        (2 * Real.logb 2 (4 * a) + 2) * c * ((m : ℝ) / Real.sqrt (Real.logb 2 (2 + m))) := by
      ring
    rw [hq]
    linarith [mul_le_mul_of_nonneg_left hmt hpc]
  have hXc : 2 * c ≤ (a * Real.sqrt (1 + Real.logb 2 b) + 2 * Real.logb 2 (4 * a) + 2) * c := by
    linarith [mul_nonneg hK hc, mul_nonneg hl4 hc]
  have hsplit : (a * Real.sqrt (1 + Real.logb 2 b) + 2 * Real.logb 2 (4 * a) + 2) * c * m /
      Real.sqrt (Real.logb 2 (2 + m)) =
      c * (a * Real.sqrt (1 + Real.logb 2 b)) * m / Real.sqrt (Real.logb 2 (2 + m)) +
      (2 * Real.logb 2 (4 * a) + 2) * c * m / Real.sqrt (Real.logb 2 (2 + m)) := by
    ring
  calc (2 : ℝ) ^ (c * L / Real.sqrt (Real.logb 2 (2 + L / B))) * (L + W' + 2) ^ c
      ≤ (2 : ℝ) ^ (c * (a * Real.sqrt (1 + Real.logb 2 b)) * m / Real.sqrt (Real.logb 2 (2 + m))) *
          ((4 * a) ^ c * ((m : ℝ) + W + 2) ^ (2 * c)) :=
        mul_le_mul hfac1 hA4 (Real.rpow_nonneg (by linarith) _) (by positivity)
    _ = (2 : ℝ) ^ (c * (a * Real.sqrt (1 + Real.logb 2 b)) * m / Real.sqrt (Real.logb 2 (2 + m))) *
          (2 : ℝ) ^ (Real.logb 2 (4 * a) * c) * ((m : ℝ) + W + 2) ^ (2 * c) := by
        rw [h4a]
        ring
    _ = (2 : ℝ) ^ (c * (a * Real.sqrt (1 + Real.logb 2 b)) * m / Real.sqrt (Real.logb 2 (2 + m)) +
          Real.logb 2 (4 * a) * c) * ((m : ℝ) + W + 2) ^ (2 * c) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (2 : ℝ) ^ (c * (a * Real.sqrt (1 + Real.logb 2 b)) * m / Real.sqrt (Real.logb 2 (2 + m)) +
          (2 * Real.logb 2 (4 * a) + 2) * c * m / Real.sqrt (Real.logb 2 (2 + m))) *
          ((m : ℝ) + W + 2) ^ ((a * Real.sqrt (1 + Real.logb 2 b) + 2 * Real.logb 2 (4 * a) + 2) * c) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
          (Real.rpow_le_rpow_of_exponent_le hX1 hXc) (Real.rpow_nonneg (by linarith) _)
          (by positivity)
    _ = (2 : ℝ) ^ ((a * Real.sqrt (1 + Real.logb 2 b) + 2 * Real.logb 2 (4 * a) + 2) * c * m /
          Real.sqrt (Real.logb 2 (2 + m))) *
          ((m : ℝ) + W + 2) ^ ((a * Real.sqrt (1 + Real.logb 2 b) + 2 * Real.logb 2 (4 * a) + 2) * c) := by
        rw [hsplit]

/-- **A2.** The space bound of `cor:genfun` for such an encoding is a (G) bound in `m`. -/
theorem gRow_space (a : ℝ) (ha : 1 ≤ a) (c : ℝ) (hc : 1 ≤ c) :
    ∃ c' : ℝ, c ≤ c' ∧ ∀ (L : ℝ) (m W W' : ℕ), 1 ≤ W → 0 ≤ L → L ≤ a * m →
      (W' : ℝ) ≤ a * ((m : ℝ) + 1) * W →
      c * (L + 1) ^ c * (Real.logb 2 ((W' : ℝ) + 2)) ^ c ≤ gSpaceB c' m W := by
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hla : 0 ≤ Real.logb 2 a := Real.logb_nonneg (by norm_num) ha
  have hc0 : (0 : ℝ) ≤ c := by linarith
  have hK0 : 0 ≤ (a + 1) * (Real.logb 2 a + 2) := mul_nonneg (by linarith) (by linarith)
  have hKc : 0 ≤ c * ((a + 1) * (Real.logb 2 a + 2)) ^ c :=
    mul_nonneg hc0 (Real.rpow_nonneg hK0 _)
  refine ⟨c * ((a + 1) * (Real.logb 2 a + 2)) ^ c + 2 * c, by linarith, ?_⟩
  intro L m W W' hW hL0 hLa hW'
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hW'0 : (0 : ℝ) ≤ W' := Nat.cast_nonneg W'
  have hM1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hM0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hℓ : (1 : ℝ) ≤ Real.logb 2 ((W : ℝ) + 2) := GArith_logb_ge_one (by linarith)
  have hℓ0 : (0 : ℝ) ≤ Real.logb 2 ((W : ℝ) + 2) := by linarith
  -- `L + 1 ≤ (a+1)(m+1)` and `(L+1)^c ≤ ((a+1)(m+1))^c`
  have hA : L + 1 ≤ (a + 1) * ((m : ℝ) + 1) := by linarith [mul_nonneg ha0 hm0]
  have hAm0 : 0 ≤ (a + 1) * ((m : ℝ) + 1) := mul_nonneg (by linarith) hM0
  have hpowL : (L + 1) ^ c ≤ ((a + 1) * ((m : ℝ) + 1)) ^ c :=
    Real.rpow_le_rpow (by linarith) hA hc0
  -- `W' + 2 ≤ a (m+1)(W+2)` and the logarithm of it
  have hq : 1 ≤ a * ((m : ℝ) + 1) := one_le_mul_of_one_le_of_one_le ha hM1
  have hW2 : (W' : ℝ) + 2 ≤ a * ((m : ℝ) + 1) * ((W : ℝ) + 2) := by
    linarith [hW', hq]
  have hW'pos : (0 : ℝ) < (W' : ℝ) + 2 := by linarith
  have hamp : (0 : ℝ) < a * ((m : ℝ) + 1) := mul_pos (by linarith) (by linarith)
  have hlog1 : Real.logb 2 ((W' : ℝ) + 2) ≤ Real.logb 2 (a * ((m : ℝ) + 1) * ((W : ℝ) + 2)) :=
    (Real.logb_le_logb (by norm_num) hW'pos (mul_pos hamp (by linarith))).mpr hW2
  have ha_ne : a ≠ 0 := (show (0 : ℝ) < a by linarith).ne'
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := (show (0 : ℝ) < (m : ℝ) + 1 by linarith).ne'
  have hW2_ne : (W : ℝ) + 2 ≠ 0 := (show (0 : ℝ) < (W : ℝ) + 2 by linarith).ne'
  have hsplit : Real.logb 2 (a * ((m : ℝ) + 1) * ((W : ℝ) + 2)) =
      Real.logb 2 a + Real.logb 2 ((m : ℝ) + 1) + Real.logb 2 ((W : ℝ) + 2) := by
    rw [Real.logb_mul hamp.ne' hW2_ne, Real.logb_mul ha_ne hm1_ne]
  have hlogm : Real.logb 2 ((m : ℝ) + 1) ≤ m := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast]
    exact GArith_succ_le_two_pow m
  have hBle : Real.logb 2 ((W' : ℝ) + 2) ≤
      Real.logb 2 a + m + Real.logb 2 ((W : ℝ) + 2) := by
    linarith [hlog1, hsplit, hlogm]
  have hD : Real.logb 2 a + m + Real.logb 2 ((W : ℝ) + 2) ≤
      (Real.logb 2 a + m + 2) * Real.logb 2 ((W : ℝ) + 2) := by
    linarith [mul_nonneg (add_nonneg hla hm0) (sub_nonneg.mpr hℓ)]
  have hB'0 : 0 ≤ Real.logb 2 ((W' : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith)
  have hBpow : (Real.logb 2 ((W' : ℝ) + 2)) ^ c ≤
      ((Real.logb 2 a + m + 2) * Real.logb 2 ((W : ℝ) + 2)) ^ c :=
    Real.rpow_le_rpow hB'0 (le_trans hBle hD) hc0
  -- the product `(a+1)(m+1)(log₂a + m + 2) ℓ ≤ K (m+1)² ℓ` with `K = (a+1)(log₂a + 2)`
  have hD' : Real.logb 2 a + m + 2 ≤ (Real.logb 2 a + 2) * ((m : ℝ) + 1) := by
    linarith [mul_nonneg hla hm0]
  have hprod : (a + 1) * ((m : ℝ) + 1) * ((Real.logb 2 a + m + 2) * Real.logb 2 ((W : ℝ) + 2)) ≤
      ((a + 1) * (Real.logb 2 a + 2)) * ((m : ℝ) + 1) ^ 2 * Real.logb 2 ((W : ℝ) + 2) := by
    have h := mul_le_mul_of_nonneg_left hD' (mul_nonneg hAm0 hℓ0)
    linarith [h]
  have hstep4 : (((a + 1) * (Real.logb 2 a + 2)) * ((m : ℝ) + 1) ^ 2 *
      Real.logb 2 ((W : ℝ) + 2)) ^ c =
      ((a + 1) * (Real.logb 2 a + 2)) ^ c * (((m : ℝ) + 1) ^ 2) ^ c *
        (Real.logb 2 ((W : ℝ) + 2)) ^ c := by
    rw [Real.mul_rpow (mul_nonneg hK0 (sq_nonneg _)) hℓ0,
      Real.mul_rpow hK0 (sq_nonneg _)]
  have hmain : (L + 1) ^ c * (Real.logb 2 ((W' : ℝ) + 2)) ^ c ≤
      ((a + 1) * (Real.logb 2 a + 2)) ^ c * ((m : ℝ) + 1) ^ (2 * c) *
        (Real.logb 2 ((W : ℝ) + 2)) ^ c := by
    calc (L + 1) ^ c * (Real.logb 2 ((W' : ℝ) + 2)) ^ c
        ≤ ((a + 1) * ((m : ℝ) + 1)) ^ c *
            ((Real.logb 2 a + m + 2) * Real.logb 2 ((W : ℝ) + 2)) ^ c :=
          mul_le_mul hpowL hBpow (Real.rpow_nonneg hB'0 _) (Real.rpow_nonneg hAm0 _)
      _ = ((a + 1) * ((m : ℝ) + 1) * ((Real.logb 2 a + m + 2) * Real.logb 2 ((W : ℝ) + 2))) ^ c :=
          (Real.mul_rpow hAm0 (mul_nonneg (by linarith) hℓ0)).symm
      _ ≤ (((a + 1) * (Real.logb 2 a + 2)) * ((m : ℝ) + 1) ^ 2 *
            Real.logb 2 ((W : ℝ) + 2)) ^ c :=
          Real.rpow_le_rpow (mul_nonneg hAm0 (mul_nonneg (by linarith) hℓ0)) hprod hc0
      _ = ((a + 1) * (Real.logb 2 a + 2)) ^ c * (((m : ℝ) + 1) ^ 2) ^ c *
            (Real.logb 2 ((W : ℝ) + 2)) ^ c := hstep4
      _ = ((a + 1) * (Real.logb 2 a + 2)) ^ c * ((m : ℝ) + 1) ^ (2 * c) *
            (Real.logb 2 ((W : ℝ) + 2)) ^ c := by
          rw [GArith_sq_rpow hM0 c]
  -- the constant `c' = c K^c + 2c`
  have hcK : c * ((a + 1) * (Real.logb 2 a + 2)) ^ c ≤
      c * ((a + 1) * (Real.logb 2 a + 2)) ^ c + 2 * c := by linarith
  have hpow2 : ((m : ℝ) + 1) ^ (2 * c) ≤
      ((m : ℝ) + 1) ^ (c * ((a + 1) * (Real.logb 2 a + 2)) ^ c + 2 * c) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hpowℓ : (Real.logb 2 ((W : ℝ) + 2)) ^ c ≤
      (Real.logb 2 ((W : ℝ) + 2)) ^ (c * ((a + 1) * (Real.logb 2 a + 2)) ^ c + 2 * c) :=
    Real.rpow_le_rpow_of_exponent_le hℓ (by linarith)
  calc c * (L + 1) ^ c * (Real.logb 2 ((W' : ℝ) + 2)) ^ c
      = c * ((L + 1) ^ c * (Real.logb 2 ((W' : ℝ) + 2)) ^ c) := by ring
    _ ≤ c * (((a + 1) * (Real.logb 2 a + 2)) ^ c * ((m : ℝ) + 1) ^ (2 * c) *
          (Real.logb 2 ((W : ℝ) + 2)) ^ c) :=
        mul_le_mul_of_nonneg_left hmain hc0
    _ = (c * ((a + 1) * (Real.logb 2 a + 2)) ^ c) * ((m : ℝ) + 1) ^ (2 * c) *
          (Real.logb 2 ((W : ℝ) + 2)) ^ c := by ring
    _ ≤ (c * ((a + 1) * (Real.logb 2 a + 2)) ^ c + 2 * c) *
          ((m : ℝ) + 1) ^ (c * ((a + 1) * (Real.logb 2 a + 2)) ^ c + 2 * c) *
          (Real.logb 2 ((W : ℝ) + 2)) ^ (c * ((a + 1) * (Real.logb 2 a + 2)) ^ c + 2 * c) :=
        mul_le_mul (mul_le_mul hcK hpow2 (Real.rpow_nonneg hM0 _) (by linarith)) hpowℓ
          (Real.rpow_nonneg hℓ0 _) (mul_nonneg (by linarith) (Real.rpow_nonneg hM0 _))
    _ = gSpaceB (c * ((a + 1) * (Real.logb 2 a + 2)) ^ c + 2 * c) m W := by
        unfold gSpaceB
        ring

end RingCSP.SpaceLogW2
