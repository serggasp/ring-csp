module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import all StepMachines.Math.SparsifyCount

/-!
# The binomial bound on the outer leaves (`oBinom`)

Pure real analysis; no project definitions.

Statement: for every `c₀` and `ε > 0` there is `k₀ ≥ 1` such that for `k' ≥ k₀`, `m ≤ c₀ p`,
`n ≤ p`: `Σ_{j ≤ n/k'} C(m + n/k', j) ≤ 2^{ε p}` (the outer walk has at most this many leaves,
unit WD-03).

Proof plan (expected 80–150 lines).
* `Groundwork.Sparsify.pow_mul_sum_choose_le_exp` (imported above with `import all`) with
  `x := 1 / k'`, `r := n / k'`, `D := m + n / k'`: `(1/k')^r · Σ ≤ exp (D / k')`, so
  `Σ ≤ k'^r · exp (D / k')`.
* `r ≤ p / k'` (real: `Nat.cast_div_le`), `D ≤ (c₀ + 1) p`; so
  `log₂ Σ ≤ p · (log₂ k' + (c₀ + 1) · log₂ e) / k'` (`Real.log_le_log`, `Real.log_pow`,
  `Real.log_exp`; or work with `Real.exp`/`Real.log` and `2^y = exp (y log 2)`,
  `Real.rpow_def_of_pos`).
* Choose `k₀` with `(log k' + (c₀ + 1)) / k' ≤ ε log 2` for all `k' ≥ k₀`: e.g. `log k' ≤ √k'`
  (`Real.log_le_rpow_div` or `Real.add_one_le_exp` at `log k' / 2`, i.e. `log x ≤ 2 √x`), so
  `(log k' + c₀ + 1)/k' ≤ (2 √k' + c₀ + 1)/k' ≤ 2/√k' + (c₀ + 1)/k'`; take
  `k₀ := ⌈(4 / (ε log 2))^2⌉₊ + ⌈2 (c₀ + 1) / (ε log 2)⌉₊ + 1`.
* `p = 0` is covered (then `m = n = 0` and the sum is `1 = 2^0`).
-/

@[expose] public section

namespace RingCSP.Group3W

/-- **Few outer leaves.** -/
theorem oBinom (c₀ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k' : ℕ, k₀ ≤ k' → ∀ m n p : ℕ, m ≤ c₀ * p → n ≤ p →
      ((∑ j ∈ Finset.range (n / k' + 1), (m + n / k').choose j : ℕ) : ℝ) ≤ 2 ^ (ε * p) := by
  set a : ℝ := ε * Real.log 2 with ha_def
  have ha : 0 < a := mul_pos hε (Real.log_pos (by norm_num))
  refine ⟨⌈(4 / a) ^ 2⌉₊ + ⌈2 * ((c₀ : ℝ) + 1) / a⌉₊ + 1, by omega, ?_⟩
  intro k' hk' m n p hm hn
  have hk1 : (1 : ℝ) ≤ k' := by exact_mod_cast (show 1 ≤ k' by omega)
  have hk0 : (0 : ℝ) < k' := by linarith
  have hkA : (4 / a) ^ 2 ≤ (k' : ℝ) := by
    have h1 := Nat.le_ceil ((4 / a) ^ 2)
    have h3 : ⌈(4 / a) ^ 2⌉₊ ≤ k' := by omega
    have h2 : ((⌈(4 / a) ^ 2⌉₊ : ℕ) : ℝ) ≤ k' := by exact_mod_cast h3
    linarith
  have hkB : 2 * ((c₀ : ℝ) + 1) / a ≤ (k' : ℝ) := by
    have h1 := Nat.le_ceil (2 * ((c₀ : ℝ) + 1) / a)
    have h3 : ⌈2 * ((c₀ : ℝ) + 1) / a⌉₊ ≤ k' := by omega
    have h2 : ((⌈2 * ((c₀ : ℝ) + 1) / a⌉₊ : ℕ) : ℝ) ≤ k' := by exact_mod_cast h3
    linarith
  -- key: log k' + c₀ + 1 ≤ a k'
  have hsq : 4 / a ≤ Real.sqrt k' := Real.le_sqrt_of_sq_le hkA
  have hsqsq : Real.sqrt k' * Real.sqrt k' = k' := Real.mul_self_sqrt hk0.le
  have hlog : Real.log k' ≤ 2 * Real.sqrt k' := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk0)
    rw [Real.log_sqrt hk0.le] at h1
    linarith
  have hA : 2 * Real.sqrt k' ≤ a / 2 * k' := by
    have h4 : 4 ≤ a * Real.sqrt k' := by
      rw [div_le_iff₀ ha] at hsq; linarith
    nlinarith [Real.sqrt_nonneg (k' : ℝ)]
  have hB : (c₀ : ℝ) + 1 ≤ a / 2 * k' := by
    rw [div_le_iff₀ ha] at hkB; linarith
  have hkey : Real.log k' + (c₀ + 1) ≤ a * k' := by linarith
  -- the binomial estimate
  set r := n / k' with hr
  set D := m + r with hD
  have hb := Groundwork.Sparsify.pow_mul_sum_choose_le_exp (x := 1 / (k' : ℝ))
    (by positivity) (by rw [div_le_one hk0]; exact hk1) (r := r) (D := D) (by omega)
  set S : ℝ := ((∑ j ∈ Finset.range (r + 1), D.choose j : ℕ) : ℝ) with hS
  have hS' : S ≤ (k' : ℝ) ^ r * Real.exp ((D : ℝ) * (1 / k')) := by
    have hpos : (0 : ℝ) < (k' : ℝ) ^ r := by positivity
    have : (1 / (k' : ℝ)) ^ r * (k' : ℝ) ^ r = 1 := by
      rw [← mul_pow, one_div, inv_mul_cancel₀ hk0.ne', one_pow]
    calc S = ((1 / (k' : ℝ)) ^ r * S) * (k' : ℝ) ^ r := by
          rw [mul_comm ((1 / (k' : ℝ)) ^ r) S, mul_assoc, this, mul_one]
      _ ≤ Real.exp ((D : ℝ) * (1 / k')) * (k' : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right hb hpos.le
      _ = _ := mul_comm _ _
  have hkpow : (k' : ℝ) ^ r = Real.exp (Real.log k' * r) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hk0]
  have h2 : (2 : ℝ) ^ (ε * p) = Real.exp (a * p) := by
    rw [Real.rpow_def_of_pos (by norm_num), ha_def]; ring_nf
  rw [h2]
  refine hS'.trans ?_
  rw [hkpow, ← Real.exp_add, Real.exp_le_exp]
  -- r ≤ p / k'
  set q : ℝ := (p : ℝ) / k' with hq
  have hpq : (p : ℝ) = q * k' := by rw [hq]; field_simp
  have hrq : (r : ℝ) ≤ q := by
    have := Nat.cast_div_le (α := ℝ) (m := n) (n := k')
    have hn' : (n : ℝ) ≤ p := by exact_mod_cast hn
    calc (r : ℝ) ≤ (n : ℝ) / k' := this
      _ ≤ q := by rw [hq]; exact div_le_div_of_nonneg_right hn' hk0.le
  have hq0 : 0 ≤ q := by positivity
  have hlog0 : 0 ≤ Real.log k' := Real.log_nonneg hk1
  have hDq : (D : ℝ) ≤ ((c₀ : ℝ) + 1) * q * k' := by
    have hm' : (m : ℝ) ≤ c₀ * p := by exact_mod_cast hm
    have : (D : ℝ) = m + r := by rw [hD]; push_cast; ring
    rw [this]
    nlinarith
  have hDk : (D : ℝ) * (1 / k') ≤ ((c₀ : ℝ) + 1) * q := by
    rw [mul_one_div, div_le_iff₀ hk0]; linarith
  have h3 : Real.log k' * r ≤ Real.log k' * q := mul_le_mul_of_nonneg_left hrq hlog0
  rw [hpq]
  nlinarith

end RingCSP.Group3W
