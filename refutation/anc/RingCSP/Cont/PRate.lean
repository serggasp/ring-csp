module

public import RingCSP.Cont.PDefs

@[expose] public section

namespace RingCSP.Cont.Pack

open RingCSPSpecCont

theorem bPar_two_le (d k : ℕ) : 2 ≤ bPar d k := by
  unfold bPar; exact le_max_left _ _

private theorem sq_le_four_pow (m : ℕ) : (m + 1) ^ 2 ≤ 4 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ 2 m]
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m <;> norm_num
    · have : (m + 1 + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := by ring_nf; nlinarith
      omega

private theorem bTarget_pos (k : ℕ) : 1 ≤ bTarget k := by
  unfold bTarget
  have : 1 ≤ Nat.log 2 (k + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have : 1 ≤ (Nat.log 2 (Nat.log 2 (k + 4)) + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith

private theorem bTarget_le (k : ℕ) : bTarget k ≤ (2 * Nat.log 2 (k + 2) + 2) ^ 2 := by
  unfold bTarget
  set l₁ := Nat.log 2 (k + 2)
  set L := Nat.log 2 (k + 4)
  have hL : L ≤ l₁ + 1 := by
    have : L ≤ Nat.log 2 ((k + 2) * 2) := Nat.log_mono_right (by omega)
    rw [Nat.log_mul_base (by norm_num) (by omega)] at this
    exact this
  have hL0 : L ≠ 0 := by
    have : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have h1 := sq_le_four_pow (Nat.log 2 L)
  have h2 := Nat.pow_log_le_self 2 hL0
  have : (Nat.log 2 L + 1) ^ 2 ≤ 4 * (l₁ + 1) := by omega
  nlinarith

private theorem bPar_le (d k : ℕ) (hd : 1 ≤ d) : bPar d k ≤ 2 * Nat.log 2 (k + 2) + 2 := by
  unfold bPar
  apply max_le (by omega)
  apply Nat.find_min'
  left
  refine le_trans (bTarget_le k) (Nat.pow_le_pow_right (by omega) (by omega))

theorem bPar_pow_le (d k : ℕ) (hd : 1 ≤ d) : 2 ^ (d * bPar d k) ≤ 2 ^ (2 * d) * (k + 2) ^ (2 * d) := by
  have h1 := bPar_le d k hd
  have h2 := Nat.pow_log_le_self 2 (show k + 2 ≠ 0 by omega)
  calc 2 ^ (d * bPar d k) ≤ 2 ^ (d * (2 * Nat.log 2 (k + 2) + 2)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ h1)
    _ = (4 * (2 ^ Nat.log 2 (k + 2)) ^ 2) ^ d := by
        rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, ← pow_mul]; ring_nf
    _ ≤ (4 * (k + 2) ^ 2) ^ d := by gcongr
    _ = 2 ^ (2 * d) * (k + 2) ^ (2 * d) := by
        rw [mul_pow, pow_mul, pow_mul]; norm_num [← pow_mul, mul_comm]

private theorem bPar_eq (d k : ℕ) : bPar d k = max 2 (Nat.find
    (p := fun b => bTarget k ≤ b ^ (2 * d) ∨ bTarget k ≤ b) ⟨bTarget k, Or.inr le_rfl⟩) := rfl

/-- `T ≤ b^{2d}` -/
private theorem bTarget_le_bPar_pow (d k : ℕ) (hd : 1 ≤ d) : bTarget k ≤ bPar d k ^ (2 * d) := by
  have hs := Nat.find_spec (p := fun b => bTarget k ≤ b ^ (2 * d) ∨ bTarget k ≤ b)
    ⟨bTarget k, Or.inr le_rfl⟩
  rw [bPar_eq]
  set b' := Nat.find (p := fun b => bTarget k ≤ b ^ (2 * d) ∨ bTarget k ≤ b)
    ⟨bTarget k, Or.inr le_rfl⟩
  have hT := bTarget_pos k
  have h : bTarget k ≤ b' ^ (2 * d) := by
    rcases hs with h | h
    · exact h
    · exact le_trans h (Nat.le_self_pow (by omega) _)
  exact le_trans h (Nat.pow_le_pow_left (le_max_right _ _) _)

/-- `b^{2d} ≤ 2^{2d} T` -/
private theorem bPar_pow_le_bTarget (d k : ℕ) : bPar d k ^ (2 * d) ≤ 2 ^ (2 * d) * bTarget k := by
  have hT := bTarget_pos k
  rw [bPar_eq]
  set b' := Nat.find (p := fun b => bTarget k ≤ b ^ (2 * d) ∨ bTarget k ≤ b)
    ⟨bTarget k, Or.inr le_rfl⟩ with hb'
  rcases Nat.lt_or_ge b' 3 with h | h
  · rw [max_eq_left (by omega)]
    exact Nat.le_mul_of_pos_right _ hT
  · rw [max_eq_right (by omega)]
    have hm := Nat.find_min (p := fun b => bTarget k ≤ b ^ (2 * d) ∨ bTarget k ≤ b)
      ⟨bTarget k, Or.inr le_rfl⟩ (m := b' - 1) (by omega)
    simp only [not_or, not_le] at hm
    calc b' ^ (2 * d) ≤ (2 * (b' - 1)) ^ (2 * d) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (2 * d) * (b' - 1) ^ (2 * d) := mul_pow _ _ _
      _ ≤ 2 ^ (2 * d) * bTarget k := Nat.mul_le_mul_left _ hm.1.le

private theorem logb_nat_lt (n : ℕ) (hn : 1 ≤ n) : Real.logb 2 n < Nat.log 2 n + 1 := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have h' : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by exact_mod_cast h
  have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn) h'
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add,
    Nat.cast_one] at this

private theorem rpow_pow_eq (x : ℝ) (hx : 0 ≤ x) (a : ℝ) (n m : ℕ) (h : a * n = m) :
    (x ^ a) ^ n = x ^ m := by
  rw [← Real.rpow_mul_natCast hx, h, Real.rpow_natCast]

set_option maxHeartbeats 800000 in
theorem pk_rate (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    (k : ℝ) / bPar d k * Real.logb 2 (bPar d k) ≤ C * pkRate d k ∧
      (k : ℝ) * (bPar d k : ℝ) ^ (d - 1) / Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) ≤
        C * pkRate d k := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have he : 1 ≤ e := by omega
  refine ⟨6 * 4 ^ (e + 2), by positivity, fun k hk => ?_⟩
  set C : ℝ := 6 * 4 ^ (e + 2) with hC
  -- the logarithms
  set l₁ := Nat.log 2 (k + 2) with hl₁
  set L := Nat.log 2 (k + 4) with hL
  set N := Nat.log 2 L with hN
  set r₁ : ℝ := Real.logb 2 ((k : ℝ) + 2) with hr₁
  set M : ℝ := Real.logb 2 ((k : ℝ) + 4) with hM
  set r₂ : ℝ := Real.logb 2 M with hr₂
  have hl₁1 : 1 ≤ l₁ := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hL2 : 2 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have e1 : (l₁ : ℝ) ≤ r₁ := by
    have := Real.natLog_le_logb (k + 2) 2; push_cast at this; exact this
  have e2 : r₁ < l₁ + 1 := by
    have := logb_nat_lt (k + 2) (by omega); push_cast at this; exact this
  have e3 : (L : ℝ) ≤ M := by
    have := Real.natLog_le_logb (k + 4) 2; push_cast at this; exact this
  have hl₁1' : (1 : ℝ) ≤ l₁ := by exact_mod_cast hl₁1
  have hr₁pos : 0 < r₁ := by linarith
  have e4 : (N : ℝ) ≤ r₂ := by
    have := Real.natLog_le_logb L 2
    push_cast at this
    refine le_trans this (Real.logb_le_logb_of_le (by norm_num) ?_ e3)
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL2
    linarith
  have e5 : r₂ ≤ N + 1 := by
    have h1 : M < L + 1 := by
      have := logb_nat_lt (k + 4) (by omega); push_cast at this; exact this
    have h2 : L + 1 ≤ 2 ^ (N + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
    have h2' : (L : ℝ) + 1 ≤ 2 ^ (N + 1) := by exact_mod_cast h2
    have hMpos : 0 < M := by have : (2 : ℝ) ≤ L := by exact_mod_cast hL2
                             linarith
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hMpos (le_trans h1.le h2')
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add,
      Nat.cast_one] at this
  have hr₂1 : 1 ≤ r₂ := by
    have : (2 : ℝ) ≤ M := le_trans (by exact_mod_cast hL2) e3
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) this
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hlog₁ : Real.logb 2 r₁ ≤ r₂ :=
    Real.logb_le_logb_of_le (by norm_num) hr₁pos
      (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith))
  -- the target
  have hT : (bTarget k : ℝ) = l₁ * ((N : ℝ) + 1) ^ 2 := by
    simp only [bTarget]; push_cast; rfl
  have hTlo : r₁ * r₂ ^ 2 ≤ 2 * (bTarget k : ℝ) := by
    rw [hT]
    have : r₂ ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by gcongr
    have : (1 : ℝ) ≤ l₁ := by exact_mod_cast hl₁1
    nlinarith
  have hThi : (bTarget k : ℝ) ≤ 4 * (r₁ * r₂ ^ 2) := by
    rw [hT]
    have : ((N : ℝ) + 1) ^ 2 ≤ (2 * r₂) ^ 2 := by gcongr; linarith
    have : (0 : ℝ) ≤ l₁ := by positivity
    nlinarith
  -- the parameter b
  set b := bPar (e + 1) k with hb
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast bPar_two_le (e + 1) k
  have hbpos : (0 : ℝ) < b := by linarith
  have hb1 : (bTarget k : ℝ) ≤ (b : ℝ) ^ (2 * (e + 1)) := by
    exact_mod_cast bTarget_le_bPar_pow (e + 1) k (by omega)
  have hb3 : (b : ℝ) ^ (2 * (e + 1)) ≤ 2 ^ (2 * (e + 1)) * (bTarget k : ℝ) := by
    exact_mod_cast bPar_pow_le_bTarget (e + 1) k
  have hb4 : (b : ℝ) ≤ 4 * r₁ := by
    have : (b : ℝ) ≤ 2 * l₁ + 2 := by exact_mod_cast bPar_le (e + 1) k (by omega)
    have : (1 : ℝ) ≤ l₁ := by exact_mod_cast hl₁1
    linarith
  have hlb : Real.logb 2 b ≤ 3 * r₂ := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hbpos hb4
    rw [Real.logb_mul (by norm_num) hr₁pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    push_cast at this
    linarith
  have hlb0 : 0 ≤ Real.logb 2 b := Real.logb_nonneg (by norm_num) (by linarith)
  -- the rate, to the power `2d`
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hP : pkRate (e + 1) k = k * r₂ ^ (1 - 1 / ((e + 1 : ℕ) : ℝ)) /
      r₁ ^ (1 / (2 * ((e + 1 : ℕ) : ℝ))) := rfl
  have hPpos : 0 ≤ pkRate (e + 1) k := by rw [hP]; positivity
  have hPn : (C * pkRate (e + 1) k) ^ (2 * (e + 1)) =
      C ^ (2 * (e + 1)) * ((k : ℝ) ^ (2 * (e + 1)) * r₂ ^ (2 * e) / r₁) := by
    rw [hP, mul_pow C, div_pow, mul_pow (k : ℝ),
      rpow_pow_eq r₂ (by linarith) _ _ (2 * e) (by push_cast; field_simp; ring),
      rpow_pow_eq r₁ hr₁pos.le _ _ 1 (by push_cast; field_simp), pow_one]
  have hn : 2 * (e + 1) ≠ 0 := by omega
  have hC6 : 2 * 3 ^ (2 * (e + 1)) ≤ C ^ (2 * (e + 1)) := by
    have h41 : (1 : ℝ) ≤ 4 ^ (e + 2) := one_le_pow₀ (by norm_num)
    have : (6 : ℝ) ≤ C := by rw [hC]; linarith
    calc (2 : ℝ) * 3 ^ (2 * (e + 1)) ≤ 2 ^ (2 * (e + 1)) * 3 ^ (2 * (e + 1)) := by
          gcongr; calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (2 * (e + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 6 ^ (2 * (e + 1)) := by rw [← mul_pow]; norm_num
      _ ≤ C ^ (2 * (e + 1)) := by gcongr
  have hr2split : r₂ ^ (2 * (e + 1)) = r₂ ^ (2 * e) * r₂ ^ 2 := by rw [← pow_add]; ring_nf
  have hCP : 0 ≤ C * pkRate (e + 1) k := mul_nonneg (by positivity) hPpos
  constructor
  · rw [← pow_le_pow_iff_left₀ (mul_nonneg (div_nonneg hk0.le hbpos.le) hlb0) hCP hn, hPn,
      div_mul_eq_mul_div, div_pow, mul_pow, div_le_iff₀ (by positivity)]
    rw [show C ^ (2 * (e + 1)) * ((k : ℝ) ^ (2 * (e + 1)) * r₂ ^ (2 * e) / r₁) *
        (b : ℝ) ^ (2 * (e + 1)) = C ^ (2 * (e + 1)) * ((k : ℝ) ^ (2 * (e + 1)) * r₂ ^ (2 * e)) *
        (b : ℝ) ^ (2 * (e + 1)) / r₁ by ring, le_div_iff₀ hr₁pos]
    have h1 : Real.logb 2 b ^ (2 * (e + 1)) ≤ 3 ^ (2 * (e + 1)) * r₂ ^ (2 * (e + 1)) := by
      rw [← mul_pow]; gcongr
    have hk' : (0 : ℝ) ≤ (k : ℝ) ^ (2 * (e + 1)) := by positivity
    have hr' : (0 : ℝ) ≤ r₂ ^ (2 * e) := by positivity
    calc (k : ℝ) ^ (2 * (e + 1)) * Real.logb 2 b ^ (2 * (e + 1)) * r₁
        ≤ (k : ℝ) ^ (2 * (e + 1)) * (3 ^ (2 * (e + 1)) * (r₂ ^ (2 * e) * r₂ ^ 2)) * r₁ := by
          rw [← hr2split]; gcongr
      _ = (k : ℝ) ^ (2 * (e + 1)) * 3 ^ (2 * (e + 1)) * r₂ ^ (2 * e) * (r₁ * r₂ ^ 2) := by ring
      _ ≤ (k : ℝ) ^ (2 * (e + 1)) * 3 ^ (2 * (e + 1)) * r₂ ^ (2 * e) *
            (2 * (b : ℝ) ^ (2 * (e + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * 3 ^ (2 * (e + 1))) * ((k : ℝ) ^ (2 * (e + 1)) * r₂ ^ (2 * e)) *
            (b : ℝ) ^ (2 * (e + 1)) := by ring
      _ ≤ C ^ (2 * (e + 1)) * ((k : ℝ) ^ (2 * (e + 1)) * r₂ ^ (2 * e)) *
            (b : ℝ) ^ (2 * (e + 1)) := by gcongr
  · simp only [Nat.add_sub_cancel]
    rw [← pow_le_pow_iff_left₀ (by positivity) hCP hn, hPn, div_pow, mul_pow,
      show 2 * (e + 1) = 2 * e + 2 by ring, pow_add (Real.sqrt r₁), pow_mul (Real.sqrt r₁),
      Real.sq_sqrt hr₁pos.le, ← pow_mul, show 2 * e + 2 = 2 * (e + 1) by ring]
    rw [div_le_iff₀ (by positivity)]
    rw [show C ^ (2 * (e + 1)) * ((k : ℝ) ^ (2 * (e + 1)) * r₂ ^ (2 * e) / r₁) * (r₁ ^ e * r₁) =
        C ^ (2 * (e + 1)) * ((k : ℝ) ^ (2 * (e + 1)) * r₂ ^ (2 * e)) * (r₁ ^ e * r₁) / r₁ by ring,
      le_div_iff₀ hr₁pos]
    -- b^{e·2(e+1)} = (b^{2(e+1)})^e ≤ (4^{e+2} r₁ r₂²)^e
    have hK : (b : ℝ) ^ (2 * (e + 1)) ≤ 4 ^ (e + 2) * (r₁ * r₂ ^ 2) := by
      calc (b : ℝ) ^ (2 * (e + 1)) ≤ 2 ^ (2 * (e + 1)) * (bTarget k : ℝ) := hb3
        _ ≤ 2 ^ (2 * (e + 1)) * (4 * (r₁ * r₂ ^ 2)) := by gcongr
        _ = 4 ^ (e + 2) * (r₁ * r₂ ^ 2) := by
          rw [pow_mul, show e + 2 = (e + 1) + 1 by ring, pow_succ]; norm_num; ring
    have hbe : (b : ℝ) ^ (e * (2 * (e + 1))) ≤ (4 ^ (e + 2)) ^ e * (r₁ ^ e * r₂ ^ (2 * e)) := by
      rw [show (b : ℝ) ^ (e * (2 * (e + 1))) = ((b : ℝ) ^ (2 * (e + 1))) ^ e by
          rw [← pow_mul, mul_comm],
        show ((4 : ℝ) ^ (e + 2)) ^ e * (r₁ ^ e * r₂ ^ (2 * e)) =
          (4 ^ (e + 2) * (r₁ * r₂ ^ 2)) ^ e by rw [mul_pow, mul_pow, ← pow_mul r₂]]
      exact pow_le_pow_left₀ (by positivity) hK e
    have hCe : ((4 : ℝ) ^ (e + 2)) ^ e ≤ C ^ (2 * (e + 1)) := by
      have h4 : (1 : ℝ) ≤ 4 ^ (e + 2) := one_le_pow₀ (by norm_num)
      calc ((4 : ℝ) ^ (e + 2)) ^ e ≤ C ^ e := by gcongr; rw [hC]; linarith
        _ ≤ C ^ (2 * (e + 1)) := pow_le_pow_right₀ (by linarith) (by omega)
    calc (k : ℝ) ^ (2 * (e + 1)) * (b : ℝ) ^ (e * (2 * (e + 1))) * r₁
        ≤ (k : ℝ) ^ (2 * (e + 1)) * ((4 ^ (e + 2)) ^ e * (r₁ ^ e * r₂ ^ (2 * e))) * r₁ := by
          gcongr
      _ ≤ (k : ℝ) ^ (2 * (e + 1)) * (C ^ (2 * (e + 1)) * (r₁ ^ e * r₂ ^ (2 * e))) * r₁ := by
          gcongr
      _ = C ^ (2 * (e + 1)) * ((k : ℝ) ^ (2 * (e + 1)) * r₂ ^ (2 * e)) * (r₁ ^ e * r₁) := by ring

end RingCSP.Cont.Pack
