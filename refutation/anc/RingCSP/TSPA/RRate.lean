module

public import RingCSP.TSPA.RArith
public import RingCSP.Cont.TRate

@[expose] public section

namespace RingCSP.TSPA

open RingCSPSpecCont RingCSPSpecHamSparse RingCSP.Cont

private lemma A2_sq_le_pow (k : ℕ) : k ^ 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h := Nat.lt_two_pow_self (n := k)
    have e1 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
    have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have e3 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    omega

private lemma A2_rate_nonneg (n : ℕ) : 0 ≤ tspRate n := by unfold tspRate; positivity

private lemma A2_div_le_rate (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / Real.logb 2 (n + 4) ≤ tspRate n := by
  have hL := TRate.L_ge n
  have hLL := TRate.LL_ge n
  set L := Real.logb 2 ((n : ℝ) + 4)
  have hs0 : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hsL : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  unfold tspRate
  calc (n : ℝ) / L ≤ n / Real.sqrt L := div_le_div_of_nonneg_left hn0 hs0 hsL
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hs0.le
      have : (1 : ℝ) ≤ Real.logb 2 L ^ 2 := by nlinarith
      nlinarith

/-- The natural number is at most `17 · 2^{10 r L}`. -/
private lemma A2_nat_le (n : ℕ) :
    (n * n) ^ rA n * (17 * (n + 1) ^ (8 * rA n)) ≤ 17 * 2 ^ (10 * rA n * (Nat.log 2 n + 1)) := by
  have h1 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  generalize hx : 2 ^ (Nat.log 2 n + 1) = x at h1
  have hnn : n * n ≤ x ^ 2 := by nlinarith
  have e : 2 ^ (10 * rA n * (Nat.log 2 n + 1)) = (x ^ 2) ^ rA n * x ^ (8 * rA n) := by
    rw [← pow_mul, ← pow_add, ← hx, ← pow_mul]; ring_nf
  rw [e]
  have a := Nat.pow_le_pow_left hnn (rA n)
  have b := Nat.pow_le_pow_left h1 (8 * rA n)
  calc (n * n) ^ rA n * (17 * (n + 1) ^ (8 * rA n))
      = 17 * ((n * n) ^ rA n * (n + 1) ^ (8 * rA n)) := by ring
    _ ≤ 17 * ((x ^ 2) ^ rA n * x ^ (8 * rA n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul a b)

/-- `log₂(n+4) ≤ 2 (⌊log₂ n⌋ + 1)` for `n ≥ 2`. -/
private lemma A2_logb_le (n : ℕ) (hn : 2 ≤ n) :
    Real.logb 2 ((n : ℝ) + 4) ≤ 2 * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
  have h1 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : n + 4 ≤ 2 ^ (2 * (Nat.log 2 n + 1)) := by
    rw [pow_mul']
    set x := 2 ^ (Nat.log 2 n + 1)
    nlinarith
  have h2' : (n : ℝ) + 4 ≤ (2 : ℝ) ^ (2 * (Nat.log 2 n + 1)) := by exact_mod_cast h2
  calc Real.logb 2 ((n : ℝ) + 4) ≤ Real.logb 2 ((2 : ℝ) ^ (2 * (Nat.log 2 n + 1))) :=
        Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2'
    _ = 2 * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
        rw [Real.logb_pow]; simp

/-- `L² ≤ 4 n` for `L = ⌊log₂ n⌋ + 1`, `n ≥ 1`. -/
private lemma A2_L_sq (n : ℕ) (hn : 1 ≤ n) : (Nat.log 2 n + 1) ^ 2 ≤ 4 * n := by
  have h := A2_sq_le_pow (Nat.log 2 n + 1)
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have e : 2 ^ (Nat.log 2 n + 1 + 1) = 4 * 2 ^ Nat.log 2 n := by ring
  omega

theorem idx_rate : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℕ, ∀ n : ℕ, 2 ≤ n →
    (((n * n) ^ rA n * (17 * (n + 1) ^ (8 * rA n)) : ℕ) : ℝ) ≤ c * (2 : ℝ) ^ (c₀ * tspRate n) := by
  refine ⟨400, by norm_num, 17, fun n hn => ?_⟩
  have hnat := A2_nat_le n
  have hmul := rA_mul_le n
  have hsq := A2_L_sq n (by omega)
  have hlog := A2_logb_le n hn
  have hdiv := A2_div_le_rate n (by omega)
  have hLg := TRate.L_ge n
  set L : ℕ := Nat.log 2 n + 1 with hLdef
  set r := rA n
  set τ := tspRate n
  set ℓ := Real.logb 2 ((n : ℝ) + 4)
  have hmulR : (r : ℝ) * (L : ℝ) ^ 2 ≤ 12 * (n : ℝ) + 2 * (L : ℝ) ^ 2 := by exact_mod_cast hmul
  have hsqR : (L : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by exact_mod_cast hsq
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hℓ0 : 0 < ℓ := by linarith
  have hnτ : (n : ℝ) ≤ ℓ * τ := by
    rw [div_le_iff₀ hℓ0] at hdiv; linarith
  have hτ0 : 0 ≤ τ := A2_rate_nonneg n
  have hn2 : (n : ℝ) ≤ 2 * L * τ := by nlinarith
  have hkey : (L : ℝ) * ((r : ℝ) * L) ≤ (L : ℝ) * (40 * τ) := by nlinarith
  have hrL : (r : ℝ) * L ≤ 40 * τ := le_of_mul_le_mul_left hkey (by linarith)
  have hexp : ((10 * r * L : ℕ) : ℝ) ≤ 400 * τ := by push_cast; nlinarith
  calc (((n * n) ^ r * (17 * (n + 1) ^ (8 * r)) : ℕ) : ℝ)
      ≤ ((17 * 2 ^ (10 * r * L) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = 17 * (2 : ℝ) ^ (((10 * r * L : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ ((17 : ℕ) : ℝ) * (2 : ℝ) ^ (400 * τ) := by
        push_cast
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hexp)) (by norm_num)

end RingCSP.TSPA
