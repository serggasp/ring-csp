module

public import RingCSP.A3.A3Defs

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

open Finset in
private lemma pe_count_rec {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ∑ μ : n.Partition, μ.parts.count d =
      Fintype.card (n - d).Partition + ∑ ν : (n - d).Partition, ν.parts.count d := by
  have h1 : ∑ μ : n.Partition, μ.parts.count d =
      ∑ μ : {μ : n.Partition // d ∈ μ.parts}, μ.1.parts.count d := by
    rw [← Finset.sum_filter_of_ne (p := fun μ : n.Partition => d ∈ μ.parts)
      (fun μ _ h => Multiset.count_ne_zero.mp h)]
    exact Finset.sum_subtype _ (by simp) _
  rw [h1, ← (Nat.Partition.partitionWithPartEquiv hd hdn).symm.sum_comp]
  simp [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Finset.sum_add_distrib, add_comm]

open Finset in
private lemma pe_count_eq (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    ∑ μ : n.Partition, μ.parts.count d =
      ∑ j ∈ range (n / d), Fintype.card (n - d * (j + 1)).Partition := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hdn : d ≤ n
    · rw [pe_count_rec hd hdn, ih (n - d) (by omega), Nat.div_eq_sub_div (by omega) hdn,
        Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have : n - d - d * (j + 1) = n - d * (j + 1 + 1) := by
          rw [Nat.sub_sub]; congr 1; ring
        rw [this]
      · simp
    · rw [Nat.div_eq_of_lt (by omega)]
      simp only [range_zero, sum_empty]
      refine Finset.sum_eq_zero fun μ _ => ?_
      rw [Multiset.count_eq_zero]
      intro h
      exact hdn (Nat.Partition.le_of_mem_parts h)

open Finset in
private lemma pe_total (n : ℕ) :
    n * Fintype.card n.Partition =
      ∑ d ∈ Icc 1 n, d * ∑ μ : n.Partition, μ.parts.count d := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.card, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun μ _ => ?_
  conv_lhs => rw [← μ.parts_sum, Finset.sum_multiset_count]
  rw [Finset.sum_subset (s₁ := μ.parts.toFinset) (s₂ := Icc 1 n)]
  · refine Finset.sum_congr rfl fun d _ => by rw [smul_eq_mul, mul_comm]
  · intro d hd
    rw [Multiset.mem_toFinset] at hd
    exact Finset.mem_Icc.mpr ⟨μ.parts_pos hd, Nat.Partition.le_of_mem_parts hd⟩
  · intro d _ hd
    rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hd
    simp [hd]

open Finset in
private lemma pe_inner (n d : ℕ) (hd : 1 ≤ d) :
    ∑ j ∈ range (n / d), Fintype.card (n - d * (j + 1)).Partition =
      ∑ k ∈ Icc 1 n, if d ∣ k then Fintype.card (n - k).Partition else 0 := by
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun j => d * (j + 1)) (range (n / d) : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    have := Nat.eq_of_mul_eq_mul_left (by omega) h
    omega
  have himg : (range (n / d)).image (fun j => d * (j + 1)) = (Icc 1 n).filter (d ∣ ·) := by
    ext k
    simp only [mem_image, mem_range, mem_filter, mem_Icc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · nlinarith
      · have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp (show j + 1 ≤ n / d by omega)
        linarith [mul_comm d (j+1)]
    · rintro ⟨⟨h1, h2⟩, ⟨c, rfl⟩⟩
      have hc : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; omega
        · exact h
      refine ⟨c - 1, ?_, ?_⟩
      · have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (show c * d ≤ n by linarith [mul_comm d c])
        omega
      · rw [Nat.sub_add_cancel hc]
  rw [← himg, Finset.sum_image (fun a ha b hb h => hinj ha hb h)]

open Finset in
private lemma pe_sigma {n k : ℕ} (hk : k ∈ Icc 1 n) :
    ArithmeticFunction.sigma 1 k = ∑ d ∈ (Icc 1 n).filter (· ∣ k), d := by
  rw [ArithmeticFunction.sigma_one_apply]
  have hk' := Finset.mem_Icc.mp hk
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨h, -⟩
    have := Nat.le_of_dvd (by omega) h
    have := Nat.pos_of_dvd_of_pos h (by omega)
    exact ⟨⟨by omega, by omega⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨h, by omega⟩

open Finset in
theorem part_euler (n : ℕ) :
    n * Fintype.card (Nat.Partition n) =
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 k * Fintype.card (Nat.Partition (n - k)) := by
  rw [pe_total]
  have : ∀ d ∈ Icc 1 n, d * ∑ μ : n.Partition, μ.parts.count d =
      ∑ k ∈ Icc 1 n, if d ∣ k then d * Fintype.card (n - k).Partition else 0 := by
    intro d hd
    rw [pe_count_eq d (Finset.mem_Icc.mp hd).1, pe_inner n d (Finset.mem_Icc.mp hd).1,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_filter, pe_sigma hk, Finset.sum_mul]

end RingCSP.A3
