module

public import RingCSP.Rcsp.SqrtDefs
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

namespace RingCSP.Rcsp

private lemma logprodU_geom (n : ℕ) (y : ℝ) :
    (∑ k ∈ Finset.Icc 1 n, y ^ k) * (1 - y) = y - y ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), add_mul, ih]
    ring

private lemma logprodU_hgeom (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (j : ℕ) :
    (1 - x) * ((j : ℝ) + 1) * x ^ j ≤ 1 - x ^ (j + 1) := by
  have hg : (∑ i ∈ Finset.range (j + 1), x ^ i) * (x - 1) = x ^ (j + 1) - 1 :=
    geom_sum_mul x (j + 1)
  have hle : ∑ i ∈ Finset.range (j + 1), x ^ j ≤ ∑ i ∈ Finset.range (j + 1), x ^ i := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact pow_le_pow_of_le_one hx0.le hx1.le hi'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  push_cast at hle
  have h1x : 0 ≤ 1 - x := by linarith
  have hG : 1 - x ^ (j + 1) = (1 - x) * (∑ i ∈ Finset.range (j + 1), x ^ i) := by
    linear_combination hg
  have hm := mul_le_mul_of_nonneg_left hle h1x
  rw [hG]
  linarith [hm]

private lemma logprodU_term (n : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (j : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (x ^ k) ^ (j + 1) / ((j : ℝ) + 1)
      ≤ x / (1 - x) * (1 / ((j : ℝ) + 1) ^ 2) := by
  have hrw : ∀ k ∈ Finset.Icc 1 n,
      (x ^ k) ^ (j + 1) / ((j : ℝ) + 1) = (x ^ (j + 1)) ^ k / ((j : ℝ) + 1) := by
    intro k _
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [Finset.sum_congr rfl hrw, ← Finset.sum_div]
  have hS0 : 0 ≤ ∑ k ∈ Finset.Icc 1 n, (x ^ (j + 1)) ^ k :=
    Finset.sum_nonneg (fun k _ => pow_nonneg (pow_nonneg hx0.le _) _)
  have hgeo := logprodU_geom n (x ^ (j + 1))
  have hyp : 0 ≤ (x ^ (j + 1)) ^ (n + 1) := pow_nonneg (pow_nonneg hx0.le _) _
  have hy : x ^ (j + 1) = x * x ^ j := by ring
  have hp : 0 < x ^ j := pow_pos hx0 j
  have hgm := logprodU_hgeom x hx0 hx1 j
  have hm : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h1x : 0 < 1 - x := by linarith
  have hden : (0 : ℝ) < (1 - x) * ((j : ℝ) + 1) ^ 2 := by positivity
  set S := ∑ k ∈ Finset.Icc 1 n, (x ^ (j + 1)) ^ k with hSdef
  have h1 : S * ((1 - x) * ((j : ℝ) + 1) * x ^ j) ≤ S * (1 - x ^ (j + 1)) :=
    mul_le_mul_of_nonneg_left hgm hS0
  have hSle : S * (1 - x ^ (j + 1)) ≤ x ^ (j + 1) := by linarith [hgeo, hyp]
  have h2 : (S * (1 - x) * ((j : ℝ) + 1)) * x ^ j ≤ x * x ^ j := by
    calc (S * (1 - x) * ((j : ℝ) + 1)) * x ^ j
        = S * ((1 - x) * ((j : ℝ) + 1) * x ^ j) := by ring
      _ ≤ S * (1 - x ^ (j + 1)) := h1
      _ ≤ x ^ (j + 1) := hSle
      _ = x * x ^ j := hy
  have h3 : S * (1 - x) * ((j : ℝ) + 1) ≤ x := le_of_mul_le_mul_right h2 hp
  have hrhs : x / (1 - x) * (1 / ((j : ℝ) + 1) ^ 2) = x / ((1 - x) * ((j : ℝ) + 1) ^ 2) := by
    rw [div_mul_div_comm, mul_one]
  have hlhs : S / ((j : ℝ) + 1) = S * (1 - x) * ((j : ℝ) + 1) / ((1 - x) * ((j : ℝ) + 1) ^ 2) := by
    rw [div_eq_div_iff (ne_of_gt hm) (ne_of_gt hden)]
    ring
  rw [hrhs, hlhs]
  exact (div_le_div_iff_of_pos_right hden).mpr h3

theorem log_prod_upper (n : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ∑ k ∈ Finset.Icc 1 n, -Real.log (1 - x ^ k) ≤ Real.pi ^ 2 / 6 * (x / (1 - x)) := by
  have hk : ∀ k ∈ Finset.Icc 1 n,
      HasSum (fun j : ℕ => (x ^ k) ^ (j + 1) / ((j : ℝ) + 1)) (-Real.log (1 - x ^ k)) := by
    intro k hk
    have hk1 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have habs : |x ^ k| < 1 := by
      rw [abs_of_pos (pow_pos hx0 k)]
      exact pow_lt_one₀ hx0.le hx1 hk1
    exact Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hsum := hasSum_sum hk
  have hzeta : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using h
  have hbound := hasSum_le
    (f := fun j : ℕ => ∑ k ∈ Finset.Icc 1 n, (x ^ k) ^ (j + 1) / ((j : ℝ) + 1))
    (g := fun j : ℕ => x / (1 - x) * (1 / ((j : ℝ) + 1) ^ 2))
    (fun j => logprodU_term n x hx0 hx1 j) hsum (hzeta.mul_left (x / (1 - x)))
  rw [mul_comm (Real.pi ^ 2 / 6)]
  exact hbound

end RingCSP.Rcsp
