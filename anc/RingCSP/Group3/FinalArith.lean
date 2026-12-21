module

public import Mathlib

@[expose] public section

namespace RingCSP.Group3

private lemma FinalArith_nat (C q c e L T : ℕ) :
    C * (q * (T + 1) * (L + c * (L + 1) ^ e + 1) ^ q + L + 1) ^ 2 ≤
      C * (q * (c + 1) ^ q + 1) ^ 2 * (T + 1) ^ 2 * (L + 1) ^ (2 * ((e + 1) * q + 1)) := by
  set P := L + 1 with hPdef
  have hP : 1 ≤ P := by omega
  have hPe : P ^ e ≤ P ^ (e + 1) := Nat.pow_le_pow_right hP (by omega)
  have hP1 : P ≤ P ^ (e + 1) := Nat.le_self_pow (by omega) P
  have h1 : L + c * P ^ e + 1 ≤ (c + 1) * P ^ (e + 1) := by
    have := Nat.mul_le_mul_left c hPe
    nlinarith
  have h2 : (L + c * P ^ e + 1) ^ q ≤ (c + 1) ^ q * P ^ ((e + 1) * q) := by
    rw [pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left h1 q
  have hE : P ^ ((e + 1) * q) ≤ P ^ ((e + 1) * q + 1) := Nat.pow_le_pow_right hP (by omega)
  have hE1 : 1 ≤ P ^ ((e + 1) * q + 1) := Nat.one_le_pow _ _ hP
  have hPE : P ≤ P ^ ((e + 1) * q + 1) := Nat.le_self_pow (n := (e + 1) * q + 1) (by omega) P
  have h3 : q * (T + 1) * (L + c * P ^ e + 1) ^ q + L + 1 ≤
      (q * (c + 1) ^ q + 1) * ((T + 1) * P ^ ((e + 1) * q + 1)) := by
    have a : q * (T + 1) * (L + c * P ^ e + 1) ^ q ≤
        q * (c + 1) ^ q * ((T + 1) * P ^ ((e + 1) * q + 1)) := by
      calc q * (T + 1) * (L + c * P ^ e + 1) ^ q
          ≤ q * (T + 1) * ((c + 1) ^ q * P ^ ((e + 1) * q + 1)) :=
            Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ hE))
        _ = _ := by ring
    have b : P ≤ (T + 1) * P ^ ((e + 1) * q + 1) := hPE.trans (Nat.le_mul_of_pos_left _ (by omega))
    have : L + 1 = P := rfl
    nlinarith
  calc C * (q * (T + 1) * (L + c * P ^ e + 1) ^ q + L + 1) ^ 2
      ≤ C * ((q * (c + 1) ^ q + 1) * ((T + 1) * P ^ ((e + 1) * q + 1))) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 2)
    _ = _ := by ring

/-- **Group3-13.** The single-tape time `C (q (T+1)(L + S + 1)^q + L + 1)^2` with a polynomial state
size `S = c (L+1)^e` and `T + 1 ≤ 2^{δ n/2 + K}` is at most `c' ⌈2^{δ n}⌉ (L + 1)^{e'}`. -/
theorem final_arith (C q c e : ℕ) (K δ : ℝ) : ∃ c' e' : ℕ, ∀ n L T : ℕ,
    (T : ℝ) + 1 ≤ 2 ^ (δ / 2 * n + K) →
    C * (q * (T + 1) * (L + c * (L + 1) ^ e + 1) ^ q + L + 1) ^ 2 ≤
      c' * ⌈(2 : ℝ) ^ (δ * n)⌉₊ * (L + 1) ^ e' := by
  refine ⟨⌈(C * (q * (c + 1) ^ q + 1) ^ 2 : ℝ) * (2 : ℝ) ^ (2 * K)⌉₊,
    2 * ((e + 1) * q + 1), fun n L T hT => ?_⟩
  refine (FinalArith_nat C q c e L T).trans ?_
  have hT2 : ((T : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (2 * K) * ⌈(2 : ℝ) ^ (δ * n)⌉₊ := by
    have h0 : (0 : ℝ) ≤ (T : ℝ) + 1 := by positivity
    calc ((T : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ (δ / 2 * n + K)) ^ 2 := pow_le_pow_left₀ h0 hT 2
      _ = (2 : ℝ) ^ (2 * K) * (2 : ℝ) ^ (δ * n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have key : ((C * (q * (c + 1) ^ q + 1) ^ 2 * (T + 1) ^ 2 * (L + 1) ^ (2 * ((e + 1) * q + 1)) : ℕ) : ℝ)
      ≤ ((⌈(C * (q * (c + 1) ^ q + 1) ^ 2 : ℝ) * (2 : ℝ) ^ (2 * K)⌉₊ * ⌈(2 : ℝ) ^ (δ * n)⌉₊ *
        (L + 1) ^ (2 * ((e + 1) * q + 1)) : ℕ) : ℝ) := by
    push_cast
    have hA : (0 : ℝ) ≤ (C * (q * (c + 1) ^ q + 1) ^ 2 : ℝ) := by positivity
    have hP : (0 : ℝ) ≤ ((L : ℝ) + 1) ^ (2 * ((e + 1) * q + 1)) := by positivity
    have hc := Nat.le_ceil ((C * (q * (c + 1) ^ q + 1) ^ 2 : ℝ) * (2 : ℝ) ^ (2 * K))
    have hceil : (0 : ℝ) ≤ ⌈(2 : ℝ) ^ (δ * n)⌉₊ := by positivity
    calc (C : ℝ) * ((q : ℝ) * ((c : ℝ) + 1) ^ q + 1) ^ 2 * ((T : ℝ) + 1) ^ 2 *
          ((L : ℝ) + 1) ^ (2 * ((e + 1) * q + 1))
        ≤ (C : ℝ) * ((q : ℝ) * ((c : ℝ) + 1) ^ q + 1) ^ 2 *
          ((2 : ℝ) ^ (2 * K) * ⌈(2 : ℝ) ^ (δ * n)⌉₊) * ((L : ℝ) + 1) ^ (2 * ((e + 1) * q + 1)) := by
          gcongr
      _ = ((C : ℝ) * ((q : ℝ) * ((c : ℝ) + 1) ^ q + 1) ^ 2 * (2 : ℝ) ^ (2 * K)) *
          ⌈(2 : ℝ) ^ (δ * n)⌉₊ * ((L : ℝ) + 1) ^ (2 * ((e + 1) * q + 1)) := by ring
      _ ≤ _ := by
          gcongr
  exact_mod_cast key

end RingCSP.Group3
