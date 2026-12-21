module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem HGEntropy_sum (N : ℕ) (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    (((range (N + 1)).filter fun i : ℕ => (i : ℝ) ≤ θ * N).sum (fun i : ℕ => (N.choose i : ℝ))) ≤
      (2 : ℝ) ^ (binEnt θ * N) := by
  have hθ1 : θ < 1 := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  set K : ℝ := (2 : ℝ) ^ (binEnt θ * N) with hK
  have hKpos : 0 < K := by positivity
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hlogK : Real.log K =
      -(θ * N * Real.log θ) - (1 - θ) * N * Real.log (1 - θ) := by
    rw [hK, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    unfold binEnt Real.logb
    field_simp
  have hpt : ∀ i ∈ (range (N + 1)).filter (fun i : ℕ => (i : ℝ) ≤ θ * N),
      (1 : ℝ) ≤ K * (θ ^ i * (1 - θ) ^ (N - i)) := by
    intro i hi
    rw [mem_filter, mem_range] at hi
    have hiN : (i : ℝ) ≤ θ * N := hi.2
    have hiN' : i ≤ N := by
      have h' : (i : ℝ) ≤ N := by nlinarith
      exact_mod_cast h'
    have hP : 0 < θ ^ i * (1 - θ) ^ (N - i) := by positivity
    rw [← Real.log_nonneg_iff (mul_pos hKpos hP), Real.log_mul hKpos.ne' hP.ne', hlogK,
      Real.log_mul (pow_pos h0 i).ne' (pow_pos h1θ _).ne', Real.log_pow, Real.log_pow,
      Nat.cast_sub hiN']
    have hLM : Real.log θ ≤ Real.log (1 - θ) := Real.log_le_log h0 (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 hiN) (sub_nonneg.2 hLM)]
  have hsum : ∑ i ∈ range (N + 1), K * (θ ^ i * (1 - θ) ^ (N - i) * (N.choose i : ℝ)) = K := by
    rw [← Finset.mul_sum]
    have h := add_pow θ (1 - θ) N
    rw [show θ + (1 - θ) = 1 by ring, one_pow] at h
    rw [← h, mul_one]
  calc ∑ i ∈ (range (N + 1)).filter (fun i : ℕ => (i : ℝ) ≤ θ * N), (N.choose i : ℝ)
      ≤ ∑ i ∈ (range (N + 1)).filter (fun i : ℕ => (i : ℝ) ≤ θ * N),
          K * (θ ^ i * (1 - θ) ^ (N - i) * (N.choose i : ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hc : (0 : ℝ) ≤ N.choose i := Nat.cast_nonneg _
        have h1' := hpt i hi
        nlinarith [mul_nonneg (sub_nonneg.2 h1') hc]
    _ ≤ ∑ i ∈ range (N + 1), K * (θ ^ i * (1 - θ) ^ (N - i) * (N.choose i : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro i _ _
        have hc : (0 : ℝ) ≤ N.choose i := Nat.cast_nonneg _
        positivity
    _ = K := hsum

theorem HGEntropy_card {W : Type} [Fintype W] [DecidableEq W] (θ : ℝ) (h0 : 0 < θ)
    (h1 : θ ≤ 1 / 2) :
    (((univ : Finset (Finset W)).filter fun S => (S.card : ℝ) ≤ θ * Fintype.card W).card : ℝ) ≤
      (2 : ℝ) ^ (binEnt θ * Fintype.card W) := by
  set n := Fintype.card W with hn
  have hset : (univ : Finset (Finset W)).filter (fun S => (S.card : ℝ) ≤ θ * n) =
      ((range (n + 1)).filter (fun i : ℕ => (i : ℝ) ≤ θ * n)).biUnion
        (fun i => powersetCard i (univ : Finset W)) := by
    ext S
    constructor
    · intro hS
      rw [mem_filter] at hS
      have hle : S.card ≤ n := Finset.card_le_univ S
      refine mem_biUnion.2 ⟨S.card, ?_, ?_⟩
      · rw [mem_filter, mem_range]
        exact ⟨by omega, hS.2⟩
      · rw [mem_powersetCard]
        exact ⟨subset_univ _, rfl⟩
    · intro hS
      obtain ⟨i, hi, hSi⟩ := mem_biUnion.1 hS
      rw [mem_filter, mem_range] at hi
      rw [mem_powersetCard] at hSi
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [hSi.2]
      exact hi.2
  have hdisj : ((range (n + 1)).filter (fun i : ℕ => (i : ℝ) ≤ θ * n) : Set ℕ).PairwiseDisjoint
      (fun i => powersetCard i (univ : Finset W)) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.2 fun S hSi hSj =>
      hij ((mem_powersetCard.1 hSi).2.symm.trans (mem_powersetCard.1 hSj).2)
  have hcard : ((univ : Finset (Finset W)).filter (fun S => (S.card : ℝ) ≤ θ * n)).card =
      ∑ i ∈ (range (n + 1)).filter (fun i : ℕ => (i : ℝ) ≤ θ * n), n.choose i := by
    rw [hset, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_powersetCard, Finset.card_univ]
  rw [hcard, Nat.cast_sum]
  exact HGEntropy_sum n θ h0 h1

end RingCSP.Sparse
