module

public import RingCSP.A3.PartEuler

@[expose] public section

namespace RingCSP.SumSq3

open ArithmeticFunction in
/-- `n S(n) = Σ_{k=1}^{n} (σ(k) + 1) S(n−k)`, `S(m) = Σ_{j ≤ m} p(j)`. -/
theorem sum_euler (n : ℕ) :
    n * ∑ j ∈ Finset.range (n + 1), Fintype.card (Nat.Partition j) =
      ∑ k ∈ Finset.Icc 1 n, (sigma 1 k + 1) *
        ∑ j ∈ Finset.range (n - k + 1), Fintype.card (Nat.Partition j) := by
  -- Term A: Σ_{j ≤ n} j p(j) = Σ_{k ∈ [1,n]} σ(k) S(n-k)
  have SumEuler_tail (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      ∑ j ∈ Finset.Icc k n, Fintype.card (Nat.Partition (j - k)) =
        ∑ i ∈ Finset.range (n - k + 1), Fintype.card (Nat.Partition i) := by
    have hI : Finset.Icc k n = Finset.Ico k (n + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hI, Finset.sum_Ico_eq_sum_range,
      show n + 1 - k = n - k + 1 by have := Finset.mem_Icc.mp hk; omega]
    simp only [Nat.add_sub_cancel_left]
  have hA : ∑ j ∈ Finset.range (n + 1), j * Fintype.card (Nat.Partition j) =
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 k *
        ∑ i ∈ Finset.range (n - k + 1), Fintype.card (Nat.Partition i) := by
    have h1 : ∑ j ∈ Finset.range (n + 1), j * Fintype.card (Nat.Partition j) =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc 1 j,
          ArithmeticFunction.sigma 1 k * Fintype.card (Nat.Partition (j - k)) :=
      Finset.sum_congr rfl fun j _ => RingCSP.A3.part_euler j
    rw [h1, Finset.sum_comm' (t' := Finset.Icc 1 n) (s' := fun k => Finset.Icc k n)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.mul_sum, SumEuler_tail k hk]
    · intro j k
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
  -- Term B: Σ_{j ≤ n} (n-j) p(j) = Σ_{k ∈ [1,n]} S(n-k)
  have hB : ∑ j ∈ Finset.range (n + 1), (n - j) * Fintype.card (Nat.Partition j) =
      ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range (n - k + 1), Fintype.card (Nat.Partition i) := by
    rw [Finset.sum_comm' (s := Finset.Icc 1 n) (t := fun k => Finset.range (n - k + 1))
      (t' := Finset.range (n + 1)) (s' := fun j => Finset.Icc 1 (n - j))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [Finset.sum_const, Nat.card_Icc]
    · intro k j
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
  -- n p(j) = j p(j) + (n - j) p(j) for j ≤ n
  have hsplit : n * ∑ j ∈ Finset.range (n + 1), Fintype.card (Nat.Partition j) =
      ∑ j ∈ Finset.range (n + 1),
        (j * Fintype.card (Nat.Partition j) + (n - j) * Fintype.card (Nat.Partition j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← add_mul, Nat.add_sub_of_le hjn]
  rw [hsplit, Finset.sum_add_distrib, hA, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end RingCSP.SumSq3
