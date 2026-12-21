module

public import RingCSP.Rcsp.PartBasic

@[expose] public section

namespace RingCSP.Rcsp

private lemma gfU_geom_le (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, y ^ m ≤ 1 / (1 - y) := by
  have hne : y ≠ 1 := ne_of_lt hy1
  have h1 : (0 : ℝ) < 1 - y := by linarith
  have key : (y ^ N - 1) / (y - 1) = (1 - y ^ N) / (1 - y) := by
    rw [show y - 1 = -(1 - y) by ring, show y ^ N - 1 = -(1 - y ^ N) by ring, neg_div_neg_eq]
  rw [geom_sum_eq hne, key]
  have : 0 ≤ y ^ N := pow_nonneg hy0 N
  gcongr
  linarith

private lemma gfU_part_mem {n : ℕ} (p : Nat.Partition n) {m : ℕ} (hm : m ∈ p.parts) :
    1 ≤ m ∧ m ≤ n := by
  refine ⟨p.parts_pos hm, ?_⟩
  rw [← p.parts_sum]
  exact Multiset.le_sum_of_mem hm

private lemma gfU_sum_eq {n : ℕ} (p : Nat.Partition n) :
    ∑ k ∈ Finset.Icc 1 n, p.parts.count k * k = n := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := by
    intro m hm
    rw [Multiset.mem_toFinset] at hm
    exact Finset.mem_Icc.mpr (gfU_part_mem p hm)
  have h := Finset.sum_multiset_count_of_subset p.parts (Finset.Icc 1 n) hsub
  rw [p.parts_sum] at h
  simp only [smul_eq_mul] at h
  exact h.symm

theorem gf_upper (n : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (pcount n : ℝ) * x ^ n ≤ ∏ k ∈ Finset.Icc 1 n, 1 / (1 - x ^ k) := by
  classical
  let t : Finset.Icc 1 n → Finset ℕ := fun _ => Finset.range (n + 1)
  let E : (↥(Finset.Icc 1 n) → ℕ) → ℕ := fun g => ∑ k : ↥(Finset.Icc 1 n), (k : ℕ) * g k
  have hprod : ∏ k ∈ Finset.Icc 1 n, 1 / (1 - x ^ k)
      = ∏ k : ↥(Finset.Icc 1 n), 1 / (1 - x ^ (k : ℕ)) := (Finset.prod_coe_sort _ _).symm
  have h1 : ∀ k : ↥(Finset.Icc 1 n), ∑ m ∈ t k, x ^ ((k : ℕ) * m) ≤ 1 / (1 - x ^ (k : ℕ)) := by
    intro k
    have hk1 : 0 < (k : ℕ) := (Finset.mem_Icc.mp k.2).1
    have hy0 : 0 ≤ x ^ (k : ℕ) := by positivity
    have hy1 : x ^ (k : ℕ) < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
    simp only [t, pow_mul]
    exact gfU_geom_le _ hy0 hy1 (n + 1)
  have h2 : ∏ k : ↥(Finset.Icc 1 n), ∑ m ∈ t k, x ^ ((k : ℕ) * m)
      = ∑ g ∈ Fintype.piFinset t, x ^ E g := by
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [E, Finset.prod_pow_eq_pow_sum]
  have h3 : ∑ g ∈ Fintype.piFinset t, x ^ E g ≤ ∏ k ∈ Finset.Icc 1 n, 1 / (1 - x ^ k) := by
    rw [hprod, ← h2]
    exact Finset.prod_le_prod₀
      (fun k _ => Finset.sum_nonneg fun m _ => by positivity) (fun k _ => h1 k)
  have h4 : (pcount n : ℝ) * x ^ n ≤ ∑ g ∈ Fintype.piFinset t, x ^ E g := by
    set S := (Fintype.piFinset t).filter (fun g => E g = n) with hSdef
    have hc : pcount n ≤ S.card := by
      unfold pcount
      rw [← Finset.card_univ]
      apply Finset.card_le_card_of_injOn (fun p : Nat.Partition n => fun k : ↥(Finset.Icc 1 n) => p.parts.count (k : ℕ))
      · intro p _
        have hsum : E (fun k => p.parts.count (k : ℕ)) = n := by
          show ∑ k : ↥(Finset.Icc 1 n), (k : ℕ) * p.parts.count (k : ℕ) = n
          calc ∑ k : ↥(Finset.Icc 1 n), (k : ℕ) * p.parts.count (k : ℕ)
              = ∑ k ∈ Finset.Icc 1 n, k * p.parts.count k :=
                Finset.sum_coe_sort (Finset.Icc 1 n) (fun k => k * p.parts.count k)
            _ = ∑ k ∈ Finset.Icc 1 n, p.parts.count k * k :=
                Finset.sum_congr rfl fun k _ => mul_comm _ _
            _ = n := gfU_sum_eq p
        have hle : ∀ k : ↥(Finset.Icc 1 n), p.parts.count (k : ℕ) * (k : ℕ) ≤ n := fun k => by
          calc p.parts.count (k : ℕ) * (k : ℕ)
              ≤ ∑ j ∈ Finset.Icc 1 n, p.parts.count j * j :=
                Finset.single_le_sum (f := fun j => p.parts.count j * j)
                  (fun i _ => Nat.zero_le _) k.2
            _ = n := gfU_sum_eq p
        rw [Finset.mem_coe, hSdef, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun k => ?_, hsum⟩
        simp only [t, Finset.mem_range]
        have hk1 : 0 < (k : ℕ) := (Finset.mem_Icc.mp k.2).1
        have h' : p.parts.count (k : ℕ) ≤ p.parts.count (k : ℕ) * (k : ℕ) :=
          Nat.le_mul_of_pos_right _ hk1
        have := hle k
        omega
      · intro p _ q _ hpq
        dsimp only at hpq
        have hc' : ∀ k ∈ Finset.Icc 1 n, p.parts.count k = q.parts.count k :=
          fun k hk => congrFun hpq ⟨k, hk⟩
        apply Nat.Partition.ext
        rw [Multiset.ext]
        intro m
        by_cases hm : m ∈ Finset.Icc 1 n
        · exact hc' m hm
        · rw [Multiset.count_eq_zero.mpr (fun h => hm (Finset.mem_Icc.mpr (gfU_part_mem p h))),
            Multiset.count_eq_zero.mpr (fun h => hm (Finset.mem_Icc.mpr (gfU_part_mem q h)))]
    have hS : (pcount n : ℝ) ≤ S.card := by exact_mod_cast hc
    calc (pcount n : ℝ) * x ^ n ≤ S.card * x ^ n :=
          mul_le_mul_of_nonneg_right hS (by positivity)
      _ = ∑ g ∈ S, x ^ E g := by
          have hconst : ∀ g ∈ S, x ^ E g = x ^ n := fun g hg => by
            rw [(Finset.mem_filter.mp hg).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ g ∈ Fintype.piFinset t, x ^ E g :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun g _ _ => by positivity)
  exact h4.trans h3

end RingCSP.Rcsp
