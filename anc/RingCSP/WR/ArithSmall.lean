module

public import RingCSP.WR.WRDefs

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

private lemma WRA3_logb_ge_two (N : ℕ) : (2 : ℝ) ≤ Real.logb 2 ((N : ℝ) + 4) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_two]
  nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

private lemma WRA3_exp_nonneg (N ν : ℕ) :
    0 ≤ ((N : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((N : ℝ) + 4)) := by
  have h2 := WRA3_logb_ge_two N
  have h1 : (0 : ℝ) ≤ Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hN : (0 : ℝ) ≤ (N : ℝ) + ν := by positivity
  positivity

theorem wrBound_mono_c {c c' : ℝ} (h : c ≤ c') (N ν : ℕ) : wrBound c N ν ≤ wrBound c' N ν := by
  unfold wrBound
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hX := WRA3_exp_nonneg N ν
  have : c * ((N : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((N : ℝ) + 4)) =
      c * (((N : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((N : ℝ) + 4))) := by ring
  rw [this]
  have : c' * ((N : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((N : ℝ) + 4)) =
      c' * (((N : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((N : ℝ) + 4))) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right h hX

theorem one_le_wrBound {c : ℝ} (hc : 0 ≤ c) (N ν : ℕ) : 1 ≤ wrBound c N ν := by
  unfold wrBound
  apply Real.one_le_rpow (by norm_num)
  have hX := WRA3_exp_nonneg N ν
  have : c * ((N : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((N : ℝ) + 4)) =
      c * (((N : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((N : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((N : ℝ) + 4))) := by ring
  rw [this]
  exact mul_nonneg hc hX

theorem arith_small (n₀ : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n ν : ℕ, n < n₀ → 1 ≤ ν →
    (bruteCost n : ℝ) ≤ wrBound c n ν := by
  have hK1 : (1 : ℝ) ≤ (bruteCost n₀ : ℝ) := by
    have : 1 ≤ bruteCost n₀ := by unfold bruteCost; omega
    exact_mod_cast this
  have hKpos : (0 : ℝ) < (bruteCost n₀ : ℝ) := by linarith
  have hlogK : 0 ≤ Real.logb 2 (bruteCost n₀ : ℝ) := Real.logb_nonneg (by norm_num) hK1
  have hn0 : (1 : ℝ) < (n₀ : ℝ) + 4 := by linarith [(Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
  have hs : 0 < Real.sqrt (Real.logb 2 ((n₀ : ℝ) + 4)) :=
    Real.sqrt_pos.mpr (Real.logb_pos (by norm_num) hn0)
  refine ⟨(Real.logb 2 (bruteCost n₀ : ℝ) + 1) * Real.sqrt (Real.logb 2 ((n₀ : ℝ) + 4)),
    mul_pos (by linarith) hs, ?_⟩
  intro n ν hn hν
  have hmono : bruteCost n ≤ bruteCost n₀ := by
    unfold bruteCost
    have h1 : 2 ^ n ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by norm_num) hn.le
    have h2 : 3 * n + 4 ≤ 3 * n₀ + 4 := by omega
    have h3 : 2 ^ n * (3 * n + 4) ≤ 2 ^ n₀ * (3 * n₀ + 4) := Nat.mul_le_mul h1 h2
    omega
  have hmonoR : (bruteCost n : ℝ) ≤ (bruteCost n₀ : ℝ) := by exact_mod_cast hmono
  have hnR : (n : ℝ) + 4 ≤ (n₀ : ℝ) + 4 := by
    have : (n : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn.le
    linarith
  have hνR : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hn4 : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have hl2 := WRA3_logb_ge_two n
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact hl2
  have hsn : 0 < Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) :=
    Real.sqrt_pos.mpr (by linarith)
  have hle : Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) ≤
      Real.sqrt (Real.logb 2 ((n₀ : ℝ) + 4)) :=
    Real.sqrt_le_sqrt ((Real.logb_le_logb (by norm_num) hn4 (by linarith)).mpr hnR)
  have hX : 1 / Real.sqrt (Real.logb 2 ((n₀ : ℝ) + 4)) ≤
      ((n : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := by
    calc 1 / Real.sqrt (Real.logb 2 ((n₀ : ℝ) + 4))
        ≤ 1 / Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := one_div_le_one_div_of_le hsn hle
      _ ≤ ((n : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
            Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := by
          gcongr
          nlinarith
  set s := Real.sqrt (Real.logb 2 ((n₀ : ℝ) + 4)) with hs_def
  set c := (Real.logb 2 (bruteCost n₀ : ℝ) + 1) * s with hc_def
  have hc0 : 0 ≤ c := (mul_pos (by linarith) hs).le
  have hcX : Real.logb 2 (bruteCost n₀ : ℝ) + 1 ≤
      c * (((n : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) := by
    have hcs : c * (1 / s) = Real.logb 2 (bruteCost n₀ : ℝ) + 1 := by
      rw [hc_def]; field_simp
    rw [← hcs]
    exact mul_le_mul_of_nonneg_left hX hc0
  have key : Real.logb 2 (bruteCost n₀ : ℝ) + 1 ≤
      c * ((n : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) := by
    rw [show c * ((n : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) =
        c * (((n : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) by ring]
    exact hcX
  calc (bruteCost n : ℝ) ≤ (bruteCost n₀ : ℝ) := hmonoR
    _ = (2 : ℝ) ^ (Real.logb 2 (bruteCost n₀ : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hKpos).symm
    _ ≤ (2 : ℝ) ^ (Real.logb 2 (bruteCost n₀ : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ (2 : ℝ) ^ (c * ((n : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((n : ℝ) + 4))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) key
    _ = wrBound c n ν := rfl

end RingCSP.WR
