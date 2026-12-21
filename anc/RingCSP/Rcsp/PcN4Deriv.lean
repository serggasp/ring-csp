module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcN1Homog

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma PcN4Deriv_t (k j : ℕ) :
    pderiv (k - 1) (t (j + 1)) = if j = k - 1 then 1 else 0 := by
  simp [t, pderiv_X, Pi.single_apply]

/-- Generic derivative formula for a Newton-type recursion `(n+1) f_{n+1} = ∑_j c_j t_{j+1} f_{n-j}`. -/
private lemma PcN4Deriv_gen (f : ℕ → V) (c : ℕ → ℚ) (h0 : f 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℚ) + 1) • f (n + 1) =
      ∑ j ∈ Finset.range (n + 1), c j • (t (j + 1) * f (n - j)))
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ n, (k : ℚ) • pderiv (k - 1) (f n) =
      if k ≤ n then c (k - 1) • f (n - k) else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | m
  · rw [if_neg (show ¬ (k ≤ 0) by omega), h0, Derivation.map_one_eq_zero, smul_zero]
  · have hD : ((m : ℚ) + 1) • pderiv (k - 1) (f (m + 1)) =
        ∑ j ∈ Finset.range (m + 1), c j • (t (j + 1) * pderiv (k - 1) (f (m - j)) +
          f (m - j) * (if j = k - 1 then 1 else 0)) := by
      have h1 := congrArg (pderiv (k - 1)) (hrec m)
      simp only [Derivation.map_smul, map_sum, Derivation.leibniz, smul_eq_mul,
        PcN4Deriv_t] at h1
      exact h1
    have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
    refine smul_right_injective (M := V) hne ?_
    show ((m : ℚ) + 1) • ((k : ℚ) • pderiv (k - 1) (f (m + 1))) =
      ((m : ℚ) + 1) • (if k ≤ m + 1 then c (k - 1) • f (m + 1 - k) else 0)
    rw [smul_comm, hD, Finset.smul_sum]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (k : ℚ) • c j • (t (j + 1) * pderiv (k - 1) (f (m - j)) +
          f (m - j) * (if j = k - 1 then 1 else 0)) =
        c j • (t (j + 1) * (if k ≤ m - j then c (k - 1) • f (m - j - k) else 0)) +
          (k : ℚ) • c j • (f (m - j) * (if j = k - 1 then 1 else 0)) := by
      intro j _
      rw [← ih (m - j) (by omega), mul_smul_comm]
      module
    have hB : ∀ j, (k : ℚ) • c j • (f (m - j) * (if j = k - 1 then (1 : V) else 0)) =
        if j = k - 1 then (k : ℚ) • c (k - 1) • f (m - (k - 1)) else 0 := by
      intro j
      split_ifs with h
      · subst h
        simp
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun j _ => hB j), Finset.sum_ite_eq']
    by_cases hkm : k ≤ m
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hkm
      have hsub : Finset.range (p + 1) ⊆ Finset.range (k + p + 1) := by
        intro x hx
        rw [Finset.mem_range] at hx ⊢
        omega
      have hz : ∀ j ∈ Finset.range (k + p + 1), j ∉ Finset.range (p + 1) →
          c j • (t (j + 1) * (if k ≤ k + p - j then c (k - 1) • f (k + p - j - k) else 0)) = 0 := by
        intro j _ hj
        rw [Finset.mem_range] at hj
        rw [if_neg (show ¬ (k ≤ k + p - j) by omega), mul_zero, smul_zero]
      have hA : ∑ j ∈ Finset.range (k + p + 1),
          c j • (t (j + 1) * (if k ≤ k + p - j then c (k - 1) • f (k + p - j - k) else 0)) =
          c (k - 1) • ((p : ℚ) + 1) • f (p + 1) := by
        rw [hrec p, Finset.smul_sum, ← Finset.sum_subset hsub hz]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [if_pos (show k ≤ k + p - j by omega), show k + p - j - k = p - j by omega,
          mul_smul_comm]
        module
      rw [hA, if_pos (show k - 1 ∈ Finset.range (k + p + 1) by
          rw [Finset.mem_range]; omega), if_pos (show k ≤ k + p + 1 by omega),
        show k + p - (k - 1) = p + 1 by omega, show k + p + 1 - k = p + 1 by omega]
      push_cast
      module
    · have hA_zero : ∑ j ∈ Finset.range (m + 1),
          c j • (t (j + 1) * (if k ≤ m - j then c (k - 1) • f (m - j - k) else 0)) = 0 :=
        Finset.sum_eq_zero (fun j _ => by
          rw [if_neg (show ¬ (k ≤ m - j) by omega), mul_zero, smul_zero])
      rw [hA_zero, zero_add]
      by_cases hk1 : k = m + 1
      · rw [if_pos (show k - 1 ∈ Finset.range (m + 1) by rw [Finset.mem_range]; omega),
          if_pos (show k ≤ m + 1 by omega), show m - (k - 1) = 0 by omega,
          show m + 1 - k = 0 by omega, show (k : ℚ) = (m : ℚ) + 1 by rw [hk1]; push_cast; ring]
      · rw [if_neg (show ¬ (k - 1 ∈ Finset.range (m + 1)) by rw [Finset.mem_range]; omega),
          if_neg (show ¬ (k ≤ m + 1) by omega), smul_zero]

theorem pderiv_hN (k n : ℕ) (hk : 1 ≤ k) :
    pderiv (k - 1) (hN n) = if k ≤ n then ((k : ℚ))⁻¹ • hN (n - k) else 0 := by
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have key := PcN4Deriv_gen hN (fun _ => (1 : ℚ)) hN_zero (fun n => by
      have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
      rw [hN_succ, smul_smul, mul_inv_cancel₀ hne, one_smul]
      simp only [one_smul]
      exact Fin.sum_univ_eq_sum_range (fun j => t (j + 1) * hN (n - j)) (n + 1)) k hk n
  simp only [one_smul] at key
  by_cases hkn : k ≤ n
  · rw [if_pos hkn] at key ⊢
    rw [← key, smul_smul, inv_mul_cancel₀ hk0, one_smul]
  · rw [if_neg hkn] at key ⊢
    rcases smul_eq_zero.mp key with h | h
    · exact absurd h hk0
    · exact h

theorem pderiv_eN (k n : ℕ) (hk : 1 ≤ k) :
    pderiv (k - 1) (eN n) = if k ≤ n then ((-1 : ℚ) ^ (k - 1) / k) • eN (n - k) else 0 := by
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have key := PcN4Deriv_gen eN (fun j => (-1 : ℚ) ^ j) eN_zero (fun n => by
      have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
      rw [eN_succ, smul_smul, mul_inv_cancel₀ hne, one_smul]
      exact Fin.sum_univ_eq_sum_range (fun j => ((-1 : ℚ) ^ j) • (t (j + 1) * eN (n - j))) (n + 1))
    k hk n
  beta_reduce at key
  by_cases hkn : k ≤ n
  · rw [if_pos hkn] at key ⊢
    have hid : pderiv (k - 1) (eN n) = (k : ℚ)⁻¹ • ((k : ℚ) • pderiv (k - 1) (eN n)) := by
      rw [smul_smul, inv_mul_cancel₀ hk0, one_smul]
    rw [hid, key, smul_smul]
    congr 1
    ring
  · rw [if_neg hkn] at key ⊢
    rcases smul_eq_zero.mp key with h | h
    · exact absurd h hk0
    · exact h

end RingCSP.Rcsp.Pc
