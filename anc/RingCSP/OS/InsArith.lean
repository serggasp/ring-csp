module

public import RingCSP.OS.Abs

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

/-- `2 Σ_{1 ≤ i ≤ m} 3^{i−1} + 1 = 3^m`. -/
theorem InsArith_geo (m : ℕ) : 2 * ∑ i ∈ Finset.Ico 1 (m + 1), 3 ^ (i - 1) + 1 = 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
    have hm : m + 1 - 1 = m := by omega
    rw [hm, pow_succ]
    linarith

theorem ins_closed (n M : ℕ) (Tv : ℕ → ℕ)
    (h : ∀ j, 1 ≤ j → Tv j ≤ 4 * n * M ^ (j - 1) + 2 * ∑ i ∈ Finset.Ico 1 j, M ^ (j - i) * Tv i) :
    ∀ j, 1 ≤ j → Tv j ≤ 4 * (3 * M) ^ (j - 1) * n := by
  intro j
  refine Nat.strong_induction_on j ?_
  intro j ih hj
  have h1 := h j hj
  -- bound the sum using the induction hypothesis
  have hsum : ∑ i ∈ Finset.Ico 1 j, M ^ (j - i) * Tv i
      ≤ ∑ i ∈ Finset.Ico 1 j, M ^ (j - i) * (4 * (3 * M) ^ (i - 1) * n) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact Nat.mul_le_mul_left _ (ih i (by omega) (by omega))
  -- each term is `4 n M^{j-1} 3^{i-1}`
  have hterm : ∀ i ∈ Finset.Ico 1 j,
      M ^ (j - i) * (4 * (3 * M) ^ (i - 1) * n) = 4 * n * M ^ (j - 1) * 3 ^ (i - 1) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hpow : M ^ (j - i) * M ^ (i - 1) = M ^ (j - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [mul_pow]
    calc M ^ (j - i) * (4 * (3 ^ (i - 1) * M ^ (i - 1)) * n)
        = (M ^ (j - i) * M ^ (i - 1)) * (4 * n * 3 ^ (i - 1)) := by ring
      _ = 4 * n * M ^ (j - 1) * 3 ^ (i - 1) := by rw [hpow]; ring
  have hsum2 : ∑ i ∈ Finset.Ico 1 j, M ^ (j - i) * (4 * (3 * M) ^ (i - 1) * n)
      = 4 * n * M ^ (j - 1) * ∑ i ∈ Finset.Ico 1 j, 3 ^ (i - 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  have hS : ∑ i ∈ Finset.Ico 1 j, M ^ (j - i) * Tv i
      ≤ 4 * n * M ^ (j - 1) * ∑ i ∈ Finset.Ico 1 j, 3 ^ (i - 1) := by
    rw [← hsum2]
    exact hsum
  have hg := InsArith_geo (j - 1)
  rw [show j - 1 + 1 = j by omega] at hg
  calc Tv j ≤ 4 * n * M ^ (j - 1) + 2 * ∑ i ∈ Finset.Ico 1 j, M ^ (j - i) * Tv i := h1
    _ ≤ 4 * n * M ^ (j - 1) + 2 * (4 * n * M ^ (j - 1) * ∑ i ∈ Finset.Ico 1 j, 3 ^ (i - 1)) := by
        linarith
    _ = 4 * (3 * M) ^ (j - 1) * n := by
        rw [mul_pow, ← hg]
        ring

end RingCSP.OS
