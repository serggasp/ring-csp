module

public import RingCSP.WR.WRDefs

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

private lemma WRA4_L_ge (x : ℝ) (hx : 0 ≤ x) : (2 : ℝ) ≤ Real.logb 2 (x + 4) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_two]
  nlinarith

private lemma WRA4_L_le (a b : ℝ) (k : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + 4 ≤ 2 ^ k * (b + 4)) : Real.logb 2 (a + 4) ≤ k + Real.logb 2 (b + 4) := by
  calc Real.logb 2 (a + 4) ≤ Real.logb 2 (2 ^ k * (b + 4)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h
    _ = k + Real.logb 2 (b + 4) := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one
          (by norm_num), mul_one]

private lemma WRA4_L_le_N (N : ℕ) : Real.logb 2 ((N : ℝ) + 4) ≤ (N : ℝ) + 2 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
  have h1 : N + 4 ≤ 2 ^ (N + 2) := by
    have := (Nat.lt_two_pow_self (n := N)); rw [pow_add]; omega
  have h2 : ((N : ℝ) + 4) ≤ ((2 ^ (N + 2) : ℕ) : ℝ) := by exact_mod_cast h1
  calc ((N : ℝ) + 4) ≤ ((2 ^ (N + 2) : ℕ) : ℝ) := h2
    _ = (2 : ℝ) ^ ((N : ℝ) + 2) := by
        rw [show ((N : ℝ) + 2) = ((N + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        push_cast; ring

theorem arith_top (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧
    ∀ N n' ν : ℕ, 1 ≤ ν → N ≤ k * n' → n' ≤ 2 ^ k * N → wrBound c n' ν + 2 ≤ wrBound c' N ν := by
  refine ⟨c * 2 ^ k * ((k : ℝ) + 1) ^ 2 + 4, by positivity, ?_⟩
  intro N n' ν hν h1 h2
  have hNr : (N : ℝ) ≤ k * n' := by exact_mod_cast h1
  have hnr : (n' : ℝ) ≤ 2 ^ k * N := by exact_mod_cast h2
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hk2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hn0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg n'
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set L := Real.logb 2 ((N : ℝ) + 4) with hLdef
  set L' := Real.logb 2 ((n' : ℝ) + 4) with hL'def
  have hL : 2 ≤ L := WRA4_L_ge _ hN0
  have hL' : 2 ≤ L' := WRA4_L_ge _ hn0
  have hLL' : L' ≤ k + L := WRA4_L_le _ _ k hn0 hN0 (by nlinarith)
  have hL'L : L ≤ k + L' := WRA4_L_le _ _ k hN0 hn0 (by nlinarith [mul_le_mul_of_nonneg_right hk2 hn0])
  set g := Real.logb 2 L with hgdef
  set g' := Real.logb 2 L' with hg'def
  have hg1 : 1 ≤ g := by
    rw [hgdef, Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact hL
  have hg'0 : 0 ≤ g' := Real.logb_nonneg (by norm_num) (by linarith)
  have hpow : L' ≤ L ^ (k + 1) := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ L - 1 by linarith) k
    rw [show 1 + (L - 1) = L by ring] at hb
    rw [pow_succ]
    have h3 : 0 ≤ (k : ℝ) * (L * (L - 1) - 1) := mul_nonneg hk0 (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right hb (show (0 : ℝ) ≤ L by linarith)]
  have hgg : g' ≤ ((k : ℝ) + 1) * g := by
    calc g' ≤ Real.logb 2 (L ^ (k + 1)) := Real.logb_le_logb_of_le (by norm_num) (by linarith) hpow
      _ = ((k : ℝ) + 1) * g := by rw [Real.logb_pow]; push_cast; ring
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hsL' : 0 < Real.sqrt L' := Real.sqrt_pos.mpr (by linarith)
  have hss : Real.sqrt L ≤ ((k : ℝ) + 1) * Real.sqrt L' := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have h3 : 0 ≤ (k : ℝ) * (L' - 1) := mul_nonneg hk0 (by linarith)
    have h4 : 0 ≤ ((k : ℝ) ^ 2 + k) * L' := by positivity
    nlinarith
  have hf : g' / Real.sqrt L' ≤ ((k : ℝ) + 1) ^ 2 * (g / Real.sqrt L) := by
    rw [div_le_iff₀ hsL', show ((k : ℝ) + 1) ^ 2 * (g / Real.sqrt L) * Real.sqrt L' =
      ((k : ℝ) + 1) ^ 2 * g * Real.sqrt L' / Real.sqrt L by ring, le_div_iff₀ hsL]
    calc g' * Real.sqrt L ≤ (((k : ℝ) + 1) * g) * (((k : ℝ) + 1) * Real.sqrt L') :=
          mul_le_mul hgg hss hsL.le (by positivity)
      _ = ((k : ℝ) + 1) ^ 2 * g * Real.sqrt L' := by ring
  set X := ((N : ℝ) + ν) * g / Real.sqrt L with hXdef
  have hX : 1 / 2 ≤ X := by
    have hsl : Real.sqrt L ≤ (N : ℝ) + 2 := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have := WRA4_L_le_N N; nlinarith
    rw [hXdef, le_div_iff₀ hsL]
    nlinarith [mul_le_mul (show (N : ℝ) + 1 ≤ N + ν by linarith) hg1 zero_le_one (by positivity)]
  have hE : c * ((n' : ℝ) + ν) * g' / Real.sqrt L' ≤ c * 2 ^ k * ((k : ℝ) + 1) ^ 2 * X := by
    have hnν : (n' : ℝ) + ν ≤ 2 ^ k * ((N : ℝ) + ν) := by nlinarith
    have hf0 : 0 ≤ g' / Real.sqrt L' := by positivity
    calc c * ((n' : ℝ) + ν) * g' / Real.sqrt L' = c * (((n' : ℝ) + ν) * (g' / Real.sqrt L')) := by
          ring
      _ ≤ c * ((2 ^ k * ((N : ℝ) + ν)) * (((k : ℝ) + 1) ^ 2 * (g / Real.sqrt L))) := by
          gcongr
      _ = c * 2 ^ k * ((k : ℝ) + 1) ^ 2 * X := by rw [hXdef]; ring
  have hA : (1 : ℝ) ≤ (2 : ℝ) ^ (c * 2 ^ k * ((k : ℝ) + 1) ^ 2 * X) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  unfold wrBound
  rw [← hLdef, ← hL'def, ← hgdef, ← hg'def]
  calc (2 : ℝ) ^ (c * ((n' : ℝ) + ν) * g' / Real.sqrt L') + 2
      ≤ (2 : ℝ) ^ (c * 2 ^ k * ((k : ℝ) + 1) ^ 2 * X) + 2 := by
        gcongr; norm_num
    _ ≤ (2 : ℝ) ^ (c * 2 ^ k * ((k : ℝ) + 1) ^ 2 * X + 2) := by
        rw [Real.rpow_add (by norm_num)]; norm_num; linarith
    _ ≤ (2 : ℝ) ^ ((c * 2 ^ k * ((k : ℝ) + 1) ^ 2 + 4) * ((N : ℝ) + ν) * g / Real.sqrt L) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [show (c * 2 ^ k * ((k : ℝ) + 1) ^ 2 + 4) * ((N : ℝ) + ν) * g / Real.sqrt L
          = (c * 2 ^ k * ((k : ℝ) + 1) ^ 2 + 4) * X by rw [hXdef]; ring]
        nlinarith

end RingCSP.WR
