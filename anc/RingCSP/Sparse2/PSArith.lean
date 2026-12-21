module

public import RingCSP.Sparse2.PSDefs

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont

theorem PSArith_rpow (C d ρ : ℕ) (r : ℝ) (hr : 0 < r) :
    (2 : ℝ) ^ ((C : ℝ) * d * ρ * Real.logb 2 r) = r ^ (C * d * ρ) := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hr]
  exact_mod_cast Real.rpow_natCast r (C * d * ρ)

theorem PSArith_r2 (j ρ : ℕ) (hρ : 1 ≤ ρ) (hj : 2 * ρ ≤ j) : (2 : ℝ) ≤ (j : ℝ) / ρ := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  rw [le_div_iff₀ hρ']
  exact_mod_cast hj

theorem PSArith_dNle (d j ρ : ℕ) (hρ : 1 ≤ ρ) (hj : ρ ≤ j) :
    (psDN d j ρ : ℝ) ≤ 2 ^ 14 * (49 * ((j : ℝ) / ρ)) ^ d := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have e : (psDN d j ρ : ℝ) = 2 ^ 14 * (((48 * j + ρ - 1) / ρ : ℕ) : ℝ) ^ d := by
    unfold psDN; push_cast; ring
  rw [e]
  gcongr
  calc (((48 * j + ρ - 1) / ρ : ℕ) : ℝ) ≤ ((48 * j + ρ - 1 : ℕ) : ℝ) / ρ := Nat.cast_div_le
    _ ≤ ((49 * j : ℕ) : ℝ) / ρ := by
        gcongr
        omega
    _ = 49 * ((j : ℝ) / ρ) := by push_cast; ring

theorem PSArith_pow_nat (d : ℕ) (hd : 1 ≤ d) : 2 ^ 14 * 49 ^ d ≤ 2 ^ (20 * d) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have : 49 ^ k ≤ (2 ^ 20) ^ k := Nat.pow_le_pow_left (by norm_num) k
  rw [show 20 * (k + 1) = 20 + 20 * k by ring, pow_add 2 20 (20 * k), pow_mul 2 20 k, pow_succ 49 k]
  calc 2 ^ 14 * (49 ^ k * 49) = (2 ^ 14 * 49) * 49 ^ k := by ring
    _ ≤ 2 ^ 20 * (2 ^ 20) ^ k := Nat.mul_le_mul (by norm_num) this

theorem PSArith_dNle2 (d j ρ : ℕ) (hd : 1 ≤ d) (hρ : 1 ≤ ρ) (hj : 2 * ρ ≤ j) :
    (psDN d j ρ : ℝ) ≤ ((j : ℝ) / ρ) ^ (21 * d) := by
  have hr := PSArith_r2 j ρ hρ hj
  refine (PSArith_dNle d j ρ hρ (by omega)).trans ?_
  have h1 : ((2 ^ 14 * 49 ^ d : ℕ) : ℝ) ≤ ((2 ^ (20 * d) : ℕ) : ℝ) := by
    exact_mod_cast PSArith_pow_nat d hd
  push_cast at h1
  have h2 : (2 : ℝ) ^ (20 * d) ≤ ((j : ℝ) / ρ) ^ (20 * d) := by gcongr
  rw [mul_pow, show 21 * d = 20 * d + d by ring, pow_add, ← mul_assoc]
  gcongr
  linarith

theorem PSArith_size (d j ρ : ℕ) (hd : 1 ≤ d) (hρ : 1 ≤ ρ) (hj : ρ ≤ j) :
    ((2 * ρ * psDN d j ρ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (21 * d) * ρ * ((j : ℝ) / ρ) ^ d := by
  have h := PSArith_dNle d j ρ hρ hj
  have h1 : (2 : ℝ) ^ 15 * 49 ^ d ≤ 2 ^ (21 * d) := by
    have := PSArith_pow_nat d hd
    have h2 : 2 ^ (20 * d) * 2 ≤ 2 ^ (21 * d) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (by rw [pow_succ]; nlinarith : 2 ^ 15 * 49 ^ d ≤ 2 ^ (21 * d))
  push_cast
  have hρ0 : (0 : ℝ) ≤ ρ := by positivity
  have hr0 : (0 : ℝ) ≤ ((j : ℝ) / ρ) ^ d := by positivity
  calc 2 * (ρ : ℝ) * psDN d j ρ ≤ 2 * ρ * (2 ^ 14 * (49 * ((j : ℝ) / ρ)) ^ d) := by gcongr
    _ = (2 ^ 15 * 49 ^ d) * ρ * ((j : ℝ) / ρ) ^ d := by rw [mul_pow]; ring
    _ ≤ (2 : ℝ) ^ (21 * d) * ρ * ((j : ℝ) / ρ) ^ d := by gcongr

theorem PSArith_dN (C₁ : ℕ) : ∃ C : ℕ, ∀ d j ρ : ℕ, 1 ≤ d → 1 ≤ ρ → 2 * ρ ≤ j →
    (((psDN d j ρ : ℝ) ^ ρ + 1) ^ 2 * ((psDN d j ρ : ℝ) + 2) ^ C₁ ≤
      C * (2 : ℝ) ^ (C * d * ρ * Real.logb 2 ((j : ℝ) / ρ))) := by
  refine ⟨4 * 3 ^ C₁ + 21 * (2 + C₁), fun d j ρ hd hρ hj => ?_⟩
  have hr := PSArith_r2 j ρ hρ hj
  set r : ℝ := (j : ℝ) / ρ
  rw [PSArith_rpow _ _ _ r (by linarith)]
  have hx1 : (1 : ℝ) ≤ ((psDN d j ρ : ℕ) : ℝ) := by
    have : 0 < psDN d j ρ := by
      unfold psDN; have : 0 < (48 * j + ρ - 1) / ρ := Nat.div_pos (by omega) (by omega)
      exact Nat.mul_pos (by positivity) (pow_pos this d)
    exact_mod_cast this
  set x : ℝ := ((psDN d j ρ : ℕ) : ℝ)
  have hxr : x ≤ r ^ (21 * d) := PSArith_dNle2 d j ρ hd hρ hj
  have hxρ : (1 : ℝ) ≤ x ^ ρ := one_le_pow₀ hx1
  have e1 : (x ^ ρ + 1) ^ 2 ≤ 4 * x ^ (2 * ρ) := by
    rw [pow_mul']; nlinarith
  have e2 : (x + 2) ^ C₁ ≤ 3 ^ C₁ * x ^ (C₁ * ρ) := by
    calc (x + 2) ^ C₁ ≤ (3 * x ^ ρ) ^ C₁ := by gcongr; nlinarith [le_self_pow₀ hx1 (show ρ ≠ 0 by omega)]
      _ = 3 ^ C₁ * x ^ (C₁ * ρ) := by rw [mul_pow, ← pow_mul, mul_comm ρ]
  have e3 : x ^ (2 * ρ) * x ^ (C₁ * ρ) ≤ r ^ ((4 * 3 ^ C₁ + 21 * (2 + C₁)) * d * ρ) := by
    rw [← pow_add]
    calc x ^ (2 * ρ + C₁ * ρ) ≤ (r ^ (21 * d)) ^ (2 * ρ + C₁ * ρ) := by gcongr
      _ = r ^ (21 * (2 + C₁) * d * ρ) := by rw [← pow_mul]; congr 1; ring
      _ ≤ r ^ ((4 * 3 ^ C₁ + 21 * (2 + C₁)) * d * ρ) := by
        apply pow_le_pow_right₀ (by linarith)
        gcongr; omega
  have h4 : (4 : ℝ) * 3 ^ C₁ ≤ ((4 * 3 ^ C₁ + 21 * (2 + C₁) : ℕ) : ℝ) := by
    push_cast; linarith
  have hp0 : (0 : ℝ) ≤ x ^ (2 * ρ) * x ^ (C₁ * ρ) := by positivity
  calc (x ^ ρ + 1) ^ 2 * (x + 2) ^ C₁ ≤ (4 * x ^ (2 * ρ)) * (3 ^ C₁ * x ^ (C₁ * ρ)) := by
        gcongr
    _ = (4 * 3 ^ C₁) * (x ^ (2 * ρ) * x ^ (C₁ * ρ)) := by ring
    _ ≤ ((4 * 3 ^ C₁ + 21 * (2 + C₁) : ℕ) : ℝ) * r ^ ((4 * 3 ^ C₁ + 21 * (2 + C₁)) * d * ρ) := by
        gcongr

theorem PSArith_L : ∃ C : ℕ, ∀ d j ρ : ℕ, 1 ≤ d → 1 ≤ ρ → 2 * ρ ≤ j →
    16 * (psN d j : ℝ) ^ 4 * (16 * Real.exp 1 * ((d * (j - ρ) : ℕ) : ℝ) / ((d * ρ : ℕ) : ℝ)) ^ (d * ρ) ≤
      C * (2 : ℝ) ^ (C * d * ρ * Real.logb 2 ((j : ℝ) / ρ)) * ((d : ℝ) * j + 2) ^ C := by
  refine ⟨16, fun d j ρ hd hρ hj => ?_⟩
  have hr := PSArith_r2 j ρ hρ hj
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [PSArith_rpow _ _ _ _ (by linarith)]
  set r : ℝ := (j : ℝ) / ρ with hrdef
  have hb : (0 : ℝ) < ((d * ρ : ℕ) : ℝ) := by push_cast; positivity
  have ha : ((d * (j - ρ) : ℕ) : ℝ) ≤ (d : ℝ) * j := by
    have : d * (j - ρ) ≤ d * j := Nat.mul_le_mul_left d (by omega)
    exact_mod_cast this
  have hab : ((d * (j - ρ) : ℕ) : ℝ) / ((d * ρ : ℕ) : ℝ) ≤ r := by
    rw [hrdef, div_le_div_iff₀ hb hρ', Nat.cast_mul d ρ]
    calc ((d * (j - ρ) : ℕ) : ℝ) * ρ ≤ (d * j) * ρ := by gcongr
      _ = j * (d * ρ) := by ring
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hr6 : (64 : ℝ) ≤ r ^ 6 := by
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ r ^ 6 := by gcongr
  have hbase0 : 0 ≤ 16 * Real.exp 1 * ((d * (j - ρ) : ℕ) : ℝ) / ((d * ρ : ℕ) : ℝ) := by
    positivity
  have hbase : 16 * Real.exp 1 * ((d * (j - ρ) : ℕ) : ℝ) / ((d * ρ : ℕ) : ℝ) ≤ r ^ 7 := by
    rw [mul_div_assoc]
    have h0 : 0 ≤ ((d * (j - ρ) : ℕ) : ℝ) / ((d * ρ : ℕ) : ℝ) := by positivity
    calc 16 * Real.exp 1 * (((d * (j - ρ) : ℕ) : ℝ) / ((d * ρ : ℕ) : ℝ)) ≤ 64 * r := by
          have : 16 * Real.exp 1 ≤ 64 := by linarith
          gcongr
      _ ≤ r ^ 6 * r := by gcongr
      _ = r ^ 7 := by ring
  have hP : (16 * Real.exp 1 * ((d * (j - ρ) : ℕ) : ℝ) / ((d * ρ : ℕ) : ℝ)) ^ (d * ρ) ≤
      r ^ (16 * d * ρ) := by
    calc _ ≤ (r ^ 7) ^ (d * ρ) := by gcongr
      _ = r ^ (7 * d * ρ) := by rw [← pow_mul]; ring_nf
      _ ≤ r ^ (16 * d * ρ) := pow_le_pow_right₀ (by linarith) (by gcongr; norm_num)
  have hN : (psN d j : ℝ) ^ 4 ≤ ((d : ℝ) * j + 2) ^ 16 := by
    unfold psN
    push_cast
    have h1 : (1 : ℝ) ≤ (d : ℝ) * j + 2 := by
      have : (0 : ℝ) ≤ (d : ℝ) * j := by positivity
      linarith
    calc (((d : ℝ) * j) ^ 2) ^ 4 = ((d : ℝ) * j) ^ 8 := by ring
      _ ≤ ((d : ℝ) * j + 2) ^ 8 := by gcongr; linarith
      _ ≤ ((d : ℝ) * j + 2) ^ 16 := pow_le_pow_right₀ h1 (by norm_num)
  calc 16 * (psN d j : ℝ) ^ 4 * (16 * Real.exp 1 * ((d * (j - ρ) : ℕ) : ℝ) / ((d * ρ : ℕ) : ℝ)) ^ (d * ρ)
      ≤ 16 * ((d : ℝ) * j + 2) ^ 16 * r ^ (16 * d * ρ) := by gcongr
    _ = ((16 : ℕ) : ℝ) * r ^ (16 * d * ρ) * ((d : ℝ) * j + 2) ^ 16 := by push_cast; ring

theorem PSArith_pow2 (ℓ : ℕ) : ℓ * (ℓ + 1) ≤ 2 ^ (ℓ + 1) := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    have := Nat.lt_two_pow_self (n := k)
    have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h2]
    nlinarith

theorem PSArith_lpa (n : ℕ) (hn : 1 ≤ n) : leastPrimeAbove n ≤ 2 * n := by
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  unfold leastPrimeAbove
  exact (Nat.find_min' _ ⟨by omega, hp⟩).trans hp2

theorem PSArith_tl (d j ρ : ℕ) (hd : 1 ≤ d) (hρ : 1 ≤ ρ) (hj : 2 * ρ ≤ j) :
    ((d : ℝ) * j + 2) ^ Nat.log 2 ρ ≤ ((j : ℝ) / ρ) ^ (4 * d * ρ) := by
  have hr := PSArith_r2 j ρ hρ hj
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  set r : ℝ := (j : ℝ) / ρ with hrdef
  set ℓ := Nat.log 2 ρ
  have hpow : 2 ^ ℓ ≤ ρ := Nat.pow_log_le_self 2 (by omega)
  have hℓρ : ℓ ≤ ρ := (Nat.lt_two_pow_self (n := ℓ)).le.trans (Nat.pow_log_le_self 2 (by omega))
  have hρlt : ρ < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) ρ
  have hjr : (j : ℝ) = ρ * r := by rw [hrdef]; field_simp
  have hdj : (2 : ℝ) ≤ (d : ℝ) * j := by
    have : 2 ≤ d * j := by nlinarith
    exact_mod_cast this
  have ht : (d : ℝ) * j + 2 ≤ (2 * d) * ρ * r := by rw [hjr] at hdj ⊢; nlinarith
  -- (2d)^ℓ ≤ r^(dρ)
  have h2d : 2 * d ≤ 2 ^ d := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have := Nat.lt_two_pow_self (n := k)
    rw [pow_succ]; omega
  have e1 : ((2 * d : ℕ) : ℝ) ^ ℓ ≤ r ^ (d * ρ) := by
    have h1 : (1 : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * d)
    calc ((2 * d : ℕ) : ℝ) ^ ℓ ≤ ((2 * d : ℕ) : ℝ) ^ ρ := pow_le_pow_right₀ h1 hℓρ
      _ ≤ ((2 ^ d : ℕ) : ℝ) ^ ρ := by gcongr
      _ = (2 : ℝ) ^ (d * ρ) := by push_cast; rw [← pow_mul]
      _ ≤ r ^ (d * ρ) := by gcongr
  -- ρ^ℓ ≤ r^(2dρ)
  have e2 : (ρ : ℝ) ^ ℓ ≤ r ^ (2 * d * ρ) := by
    have hn : ρ ^ ℓ ≤ 2 ^ (2 * ρ) := by
      calc ρ ^ ℓ ≤ (2 ^ (ℓ + 1)) ^ ℓ := Nat.pow_le_pow_left hρlt.le ℓ
        _ = 2 ^ (ℓ * (ℓ + 1)) := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ (2 ^ (ℓ + 1)) := Nat.pow_le_pow_right (by norm_num) (PSArith_pow2 ℓ)
        _ ≤ 2 ^ (2 * ρ) := Nat.pow_le_pow_right (by norm_num)
            (by rw [pow_succ]; omega)
    calc (ρ : ℝ) ^ ℓ = ((ρ ^ ℓ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((2 ^ (2 * ρ) : ℕ) : ℝ) := by exact_mod_cast hn
      _ = (2 : ℝ) ^ (2 * ρ) := by push_cast; rfl
      _ ≤ r ^ (2 * ρ) := by gcongr
      _ ≤ r ^ (2 * d * ρ) := pow_le_pow_right₀ (by linarith) (by nlinarith)
  have e3 : r ^ ℓ ≤ r ^ (d * ρ) := pow_le_pow_right₀ (by linarith) (by nlinarith)
  calc ((d : ℝ) * j + 2) ^ ℓ ≤ ((2 * d) * ρ * r) ^ ℓ := by gcongr
    _ = ((2 * d : ℕ) : ℝ) ^ ℓ * (ρ : ℝ) ^ ℓ * r ^ ℓ := by push_cast; rw [mul_pow, mul_pow]
    _ ≤ r ^ (d * ρ) * r ^ (2 * d * ρ) * r ^ (d * ρ) := by gcongr
    _ = r ^ (4 * d * ρ) := by rw [← pow_add, ← pow_add]; ring_nf

theorem PSArith_pp (C₁ : ℕ) : ∃ C : ℕ, ∀ d j ρ : ℕ, 1 ≤ d → 1 ≤ ρ → 2 * ρ ≤ j →
    Real.logb 2 ((d : ℝ) * j) ≤ ρ →
    ((psN d j : ℝ) + 2) ^ (C₁ * (1 + Nat.log 2 ρ)) * (2 : ℝ) ^ (C₁ * d * ρ) ≤
      C * (2 : ℝ) ^ (C * d * ρ * Real.logb 2 ((j : ℝ) / ρ)) * ((d : ℝ) * j + 2) ^ C := by
  refine ⟨9 * C₁ + 2 * C₁ + 1, fun d j ρ hd hρ hj _ => ?_⟩
  have hr := PSArith_r2 j ρ hρ hj
  rw [PSArith_rpow _ _ _ _ (by linarith)]
  have htl := PSArith_tl d j ρ hd hρ hj
  set r : ℝ := (j : ℝ) / ρ
  set t : ℝ := (d : ℝ) * j + 2
  set ℓ := Nat.log 2 ρ
  have ht1 : (1 : ℝ) ≤ t := by
    have : (0 : ℝ) ≤ (d : ℝ) * j := by positivity
    linarith
  have hN : (psN d j : ℝ) + 2 ≤ t ^ 2 := by
    unfold psN; push_cast
    have : (0 : ℝ) ≤ (d : ℝ) * j := by positivity
    nlinarith
  have e1 : ((psN d j : ℝ) + 2) ^ (C₁ * (1 + ℓ)) ≤ t ^ (2 * C₁) * r ^ (8 * C₁ * d * ρ) := by
    calc ((psN d j : ℝ) + 2) ^ (C₁ * (1 + ℓ)) ≤ (t ^ 2) ^ (C₁ * (1 + ℓ)) := by gcongr
      _ = t ^ (2 * C₁) * (t ^ ℓ) ^ (2 * C₁) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
      _ ≤ t ^ (2 * C₁) * (r ^ (4 * d * ρ)) ^ (2 * C₁) := by gcongr
      _ = t ^ (2 * C₁) * r ^ (8 * C₁ * d * ρ) := by rw [← pow_mul]; ring_nf
  have e2 : (2 : ℝ) ^ (C₁ * d * ρ) ≤ r ^ (C₁ * d * ρ) := by gcongr
  have e3 : r ^ (8 * C₁ * d * ρ) * r ^ (C₁ * d * ρ) ≤ r ^ ((9 * C₁ + 2 * C₁ + 1) * d * ρ) := by
    rw [← pow_add]
    refine pow_le_pow_right₀ (by linarith) ?_
    rw [show 8 * C₁ * d * ρ + C₁ * d * ρ = (8 * C₁ + C₁) * d * ρ by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have e4 : t ^ (2 * C₁) ≤ t ^ (9 * C₁ + 2 * C₁ + 1) := pow_le_pow_right₀ ht1 (by omega)
  have hC : (1 : ℝ) ≤ ((9 * C₁ + 2 * C₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 9 * C₁ + 2 * C₁ + 1)
  calc ((psN d j : ℝ) + 2) ^ (C₁ * (1 + ℓ)) * (2 : ℝ) ^ (C₁ * d * ρ)
      ≤ (t ^ (2 * C₁) * r ^ (8 * C₁ * d * ρ)) * r ^ (C₁ * d * ρ) := by gcongr
    _ = t ^ (2 * C₁) * (r ^ (8 * C₁ * d * ρ) * r ^ (C₁ * d * ρ)) := by ring
    _ ≤ t ^ (9 * C₁ + 2 * C₁ + 1) * r ^ ((9 * C₁ + 2 * C₁ + 1) * d * ρ) := by gcongr
    _ ≤ ((9 * C₁ + 2 * C₁ + 1 : ℕ) : ℝ) * r ^ ((9 * C₁ + 2 * C₁ + 1) * d * ρ) *
          t ^ (9 * C₁ + 2 * C₁ + 1) := by
        have : (0 : ℝ) ≤ t ^ (9 * C₁ + 2 * C₁ + 1) * r ^ ((9 * C₁ + 2 * C₁ + 1) * d * ρ) := by
          positivity
        nlinarith

theorem PSArith_out : ∃ C : ℕ, ∀ n d j ρ : ℕ, 1 ≤ n → 1 ≤ d → 1 ≤ ρ → 2 * ρ ≤ j →
    ((((leastPrimeAbove n - 1) * leastPrimeAbove n * psDN d j ρ ^ ρ : ℕ) : ℝ) ≤
      C * (2 : ℝ) ^ (C * d * ρ * Real.logb 2 ((j : ℝ) / ρ)) * ((n : ℝ) + 2) ^ C) := by
  refine ⟨21, fun n d j ρ hn hd hρ hj => ?_⟩
  have hr := PSArith_r2 j ρ hρ hj
  rw [PSArith_rpow _ _ _ _ (by linarith)]
  have hP := PSArith_lpa n hn
  have hA : (leastPrimeAbove n - 1) * leastPrimeAbove n ≤ 4 * (n + 2) ^ 2 := by
    have : (leastPrimeAbove n - 1) * leastPrimeAbove n ≤ leastPrimeAbove n * leastPrimeAbove n :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    nlinarith
  have hA' : (((leastPrimeAbove n - 1) * leastPrimeAbove n : ℕ) : ℝ) ≤ 4 * ((n : ℝ) + 2) ^ 2 := by
    exact_mod_cast hA
  have hB : ((psDN d j ρ : ℕ) : ℝ) ^ ρ ≤ ((j : ℝ) / ρ) ^ (21 * d * ρ) := by
    rw [pow_mul]
    gcongr
    exact PSArith_dNle2 d j ρ hd hρ hj
  have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  have e : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + 2) ^ 21 := pow_le_pow_right₀ hn2 (by norm_num)
  rw [Nat.cast_mul, Nat.cast_pow]
  have h0 : (0 : ℝ) ≤ ((j : ℝ) / ρ) ^ (21 * d * ρ) := by positivity
  calc (((leastPrimeAbove n - 1) * leastPrimeAbove n : ℕ) : ℝ) * ((psDN d j ρ : ℕ) : ℝ) ^ ρ
      ≤ (4 * ((n : ℝ) + 2) ^ 21) * ((j : ℝ) / ρ) ^ (21 * d * ρ) := by
        gcongr
        linarith
    _ ≤ ((21 : ℕ) : ℝ) * ((j : ℝ) / ρ) ^ (21 * d * ρ) * ((n : ℝ) + 2) ^ 21 := by
        have : (0 : ℝ) ≤ ((n : ℝ) + 2) ^ 21 * ((j : ℝ) / ρ) ^ (21 * d * ρ) := by positivity
        push_cast; nlinarith

end RingCSP.Sparse2
