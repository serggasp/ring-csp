module

public import RingCSP.TspRand.RDefs

@[expose] public section

namespace RingCSP.TspRand

/-- `τ(n) ≥ 0`. -/
theorem trRate_nonneg (n : ℕ) : 0 ≤ RingCSPSpecTspRand.trRate n := by
  unfold RingCSPSpecTspRand.trRate
  apply div_nonneg _ (Real.sqrt_nonneg _)
  apply mul_nonneg (Nat.cast_nonneg n)
  apply Real.logb_nonneg (by norm_num)
  have h2 : (2 : ℝ) ≤ (n : ℝ) + 4 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 ((n : ℝ) + 4) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

/-- The time arithmetic of `thm:tsp` (copy of `F2_arith`). -/
theorem fa_arith (c C e : ℕ) (c₀ r : ℝ) (hr : 0 ≤ r) (hc₀ : 0 < c₀) (Λ P T : ℕ)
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

/-- The squared measure (copy of `F2_lam_sq`): `Λ² ≤ C 2^{2 c₀ r} (P+1)^C` for `C ≥ c_L² + 1`. -/
theorem fa_lam_sq (Λ P cL C : ℕ) (c₀ r : ℝ) (hC : cL * cL + 1 ≤ C)
    (hL : (Λ : ℝ) ≤ cL * (2 : ℝ) ^ (c₀ * r)) :
    ((Λ ^ 2 : ℕ) : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ ((2 * c₀) * r) * ((P : ℝ) + 1) ^ C := by
  have hC' : (cL : ℝ) * cL + 1 ≤ C := by exact_mod_cast hC
  have hpow : ((2 : ℝ) ^ (c₀ * r)) ^ 2 = (2 : ℝ) ^ ((2 * c₀) * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hP1 : (1 : ℝ) ≤ ((P : ℝ) + 1) ^ C :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) P])
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((2 * c₀) * r) := by positivity
  have hsq : (Λ : ℝ) ^ 2 ≤ ((cL : ℝ) * (2 : ℝ) ^ (c₀ * r)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg Λ) hL 2
  have hcL : (cL : ℝ) ^ 2 ≤ C := by rw [sq]; linarith
  calc ((Λ ^ 2 : ℕ) : ℝ) = (Λ : ℝ) ^ 2 := Nat.cast_pow Λ 2
    _ ≤ ((cL : ℝ) * (2 : ℝ) ^ (c₀ * r)) ^ 2 := hsq
    _ = (cL : ℝ) ^ 2 * (2 : ℝ) ^ ((2 * c₀) * r) := by rw [mul_pow, hpow]
    _ ≤ (C : ℝ) * (2 : ℝ) ^ ((2 * c₀) * r) := mul_le_mul_of_nonneg_right hcL hpos.le
    _ ≤ (C : ℝ) * (2 : ℝ) ^ ((2 * c₀) * r) * ((P : ℝ) + 1) ^ C :=
        le_mul_of_one_le_right (by positivity) hP1

/-- The space arithmetic (copy of `F2_space`): `S ≤ c (P+2)^e` gives `S ≤ c (2C)^e (P+1)^{(C+1)e}`. -/
theorem fa_space (c C e P S : ℕ) (hC : 1 ≤ C) (hS : S ≤ c * (P + 2) ^ e) :
    S ≤ c * (2 * C) ^ e * (P + 1) ^ ((C + 1) * e) := by
  have h1 : (P + 2) ^ e ≤ (2 * (P + 1)) ^ e := Nat.pow_le_pow_left (by omega) e
  have h2 : (2 * (P + 1)) ^ e = 2 ^ e * (P + 1) ^ e := mul_pow _ _ _
  have h3 : 2 ^ e ≤ (2 * C) ^ e := Nat.pow_le_pow_left (by omega) e
  have h4 : (P + 1) ^ e ≤ (P + 1) ^ ((C + 1) * e) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc S ≤ c * (P + 2) ^ e := hS
    _ ≤ c * (2 ^ e * (P + 1) ^ e) := by rw [← h2]; exact Nat.mul_le_mul_left c h1
    _ ≤ c * ((2 * C) ^ e * (P + 1) ^ ((C + 1) * e)) :=
        Nat.mul_le_mul_left c (Nat.mul_le_mul h3 h4)
    _ = c * (2 * C) ^ e * (P + 1) ^ ((C + 1) * e) := by ring

end RingCSP.TspRand
