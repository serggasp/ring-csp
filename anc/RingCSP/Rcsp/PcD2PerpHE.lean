module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcD0Perp
public import RingCSP.Rcsp.PcN2Newton
public import RingCSP.Rcsp.PcN4Deriv

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma pcD2_pd_apply (k : ℕ) (f : V) : pd k f = pderiv k f := rfl

private lemma pcD2_nab_apply (k : ℕ) (f : V) : nab k f = (k : ℚ) • pderiv (k - 1) f := rfl

private lemma pcD2_sum_fin (G : ℕ → V) (N : ℕ) :
    ∑ k : Fin (N + 1 + 1), G k = ∑ k ∈ Finset.range N, G k + G N + G (N + 1) := by
  rw [Fin.sum_univ_eq_sum_range G (N + 1 + 1), Finset.sum_range_succ, Finset.sum_range_succ]

private lemma pcD2_hinv (k : ℕ) : ((k + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)⁻¹ = 1 :=
  mul_inv_cancel₀ (by positivity)

private lemma pcD2_scal (j : ℕ) :
    ((j + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (j + 1 - 1) / ((j + 1 : ℕ) : ℚ)) = (-1 : ℚ) ^ j := by
  rw [Nat.add_sub_cancel]
  have : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

private lemma pcD2_sign (k : ℕ) :
    (-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (k + 1 - 1) / ((k + 1 : ℕ) : ℚ)) = 1 := by
  rw [mul_assoc, pcD2_scal k, ← mul_pow]
  norm_num

private lemma pcD2_hN_one : hN 1 = t 1 := by
  show hN (0 + 1) = t 1
  rw [hN_succ]
  simp [hN_zero]

private lemma pcD2_eN_one : eN 1 = t 1 := by
  show eN (0 + 1) = t 1
  rw [eN_succ]
  simp [eN_zero]

private lemma pcD2_perp_h1_e (n : ℕ) :
    perp (hN 1) (eN n) = if 1 ≤ n then eN (n - 1) else 0 := by
  rw [pcD2_hN_one, perp_t 1 le_rfl, pcD2_nab_apply]
  rw [pderiv_eN 1 n le_rfl]
  split_ifs <;> simp

private lemma pcD2_perp_e1_h (n : ℕ) :
    perp (eN 1) (hN n) = if 1 ≤ n then hN (n - 1) else 0 := by
  rw [pcD2_eN_one, perp_t 1 le_rfl, pcD2_nab_apply]
  rw [pderiv_hN 1 n le_rfl]
  split_ifs <;> simp

theorem perp_hN_hN (m n : ℕ) : perp (hN m) (hN n) = if m ≤ n then hN (n - m) else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp [hN_zero]
    · have hterm : ∀ k : ℕ, k ≤ m →
          perp (t (k + 1)) (perp (hN (m - k)) (hN n)) = if m + 1 ≤ n then hN (n - (m + 1)) else 0 := by
        intro k hk
        rw [ih (m - k) (by omega)]
        by_cases hmn : m + 1 ≤ n
        · rw [if_pos (by omega : m - k ≤ n), if_pos hmn, perp_t (k + 1) (by omega),
            pcD2_nab_apply]
          have key := pderiv_hN (k + 1) (n - (m - k)) (by omega)
          rw [if_pos (by omega : k + 1 ≤ n - (m - k))] at key
          rw [key, smul_smul, pcD2_hinv k, one_smul]
          rw [show n - (m - k) - (k + 1) = n - (m + 1) by omega]
        · by_cases h1 : m - k ≤ n
          · rw [if_pos h1, if_neg hmn, perp_t (k + 1) (by omega), pcD2_nab_apply]
            have key := pderiv_hN (k + 1) (n - (m - k)) (by omega)
            rw [if_neg (by omega : ¬ (k + 1 ≤ n - (m - k)))] at key
            rw [key, smul_zero]
          · rw [if_neg h1, if_neg hmn, map_zero]
      rw [hN_succ m, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
      simp only [perp_mul_apply]
      rw [Finset.sum_congr rfl (fun (k : Fin (m + 1)) _ => hterm k (Nat.lt_succ_iff.mp k.2))]
      have hc : ((m : ℚ) + 1)⁻¹ * ((m + 1 : ℕ) : ℚ) = 1 := by
        push_cast
        exact inv_mul_cancel₀ (by positivity)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ,
        smul_smul, hc, one_smul]

theorem perp_eN_eN (m n : ℕ) : perp (eN m) (eN n) = if m ≤ n then eN (n - m) else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp [eN_zero]
    · have hterm : ∀ k : ℕ, k ≤ m →
          (-1 : ℚ) ^ k • perp (t (k + 1)) (perp (eN (m - k)) (eN n)) =
            if m + 1 ≤ n then eN (n - (m + 1)) else 0 := by
        intro k hk
        rw [ih (m - k) (by omega)]
        by_cases hmn : m + 1 ≤ n
        · rw [if_pos (by omega : m - k ≤ n), if_pos hmn, perp_t (k + 1) (by omega),
            pcD2_nab_apply]
          have key := pderiv_eN (k + 1) (n - (m - k)) (by omega)
          rw [if_pos (by omega : k + 1 ≤ n - (m - k))] at key
          rw [key, smul_smul, smul_smul, pcD2_sign k, one_smul]
          rw [show n - (m - k) - (k + 1) = n - (m + 1) by omega]
        · by_cases h1 : m - k ≤ n
          · rw [if_pos h1, if_neg hmn, perp_t (k + 1) (by omega), pcD2_nab_apply]
            have key := pderiv_eN (k + 1) (n - (m - k)) (by omega)
            rw [if_neg (by omega : ¬ (k + 1 ≤ n - (m - k)))] at key
            rw [key, smul_zero, smul_zero]
          · rw [if_neg h1, if_neg hmn, map_zero, smul_zero]
      rw [eN_succ m, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, perp_mul_apply]
      rw [Finset.sum_congr rfl (fun (k : Fin (m + 1)) _ => hterm k (Nat.lt_succ_iff.mp k.2))]
      have hc : ((m : ℚ) + 1)⁻¹ * ((m + 1 : ℕ) : ℚ) = 1 := by
        push_cast
        exact inv_mul_cancel₀ (by positivity)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ,
        smul_smul, hc, one_smul]

theorem perp_hN_eN (m n : ℕ) :
    perp (hN m) (eN n) = if m = 0 then eN n else if m = 1 ∧ 1 ≤ n then eN (n - 1) else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · simp [hN_zero]
      · rw [pcD2_perp_h1_e]
        simp
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 + 1 := ⟨m - 2, by omega⟩
      rw [if_neg (by omega : ¬ (j + 1 + 1 = 0)),
        if_neg (by omega : ¬ (j + 1 + 1 = 1 ∧ 1 ≤ n))]
      rw [hN_succ (j + 1), map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
      simp only [perp_mul_apply]
      rw [pcD2_sum_fin (fun k => perp (t (k + 1)) (perp (hN (j + 1 - k)) (eN n))) j]
      have hz : ∑ k ∈ Finset.range j, perp (t (k + 1)) (perp (hN (j + 1 - k)) (eN n)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [ih (j + 1 - k) (by omega)]
        have h1 : ¬ (j + 1 - k = 0) := by omega
        have h2 : ¬ (j + 1 - k = 1 ∧ 1 ≤ n) := by omega
        rw [if_neg h1, if_neg h2, map_zero]
      have hGj : perp (t (j + 1)) (perp (hN (j + 1 - j)) (eN n)) =
          if j + 1 + 1 ≤ n then (-1 : ℚ) ^ j • eN (n - (j + 1 + 1)) else 0 := by
        rw [show j + 1 - j = 1 by omega, pcD2_perp_h1_e]
        by_cases h1 : 1 ≤ n
        · rw [if_pos h1, perp_t (j + 1) (by omega), pcD2_nab_apply]
          have key := pderiv_eN (j + 1) (n - 1) (by omega)
          rw [key]
          by_cases h2 : j + 1 + 1 ≤ n
          · rw [if_pos (by omega : j + 1 ≤ n - 1), if_pos h2,
              show n - 1 - (j + 1) = n - (j + 1 + 1) by omega, smul_smul, pcD2_scal j]
          · rw [if_neg (by omega : ¬ (j + 1 ≤ n - 1)), if_neg h2, smul_zero]
        · have h2 : ¬ (j + 1 + 1 ≤ n) := by omega
          rw [if_neg h1, map_zero, if_neg h2]
      have hGj1 : perp (t (j + 1 + 1)) (perp (hN (j + 1 - (j + 1))) (eN n)) =
          if j + 1 + 1 ≤ n then (-1 : ℚ) ^ (j + 1) • eN (n - (j + 1 + 1)) else 0 := by
        rw [show j + 1 - (j + 1) = 0 by omega, hN_zero, map_one, Module.End.one_apply]
        rw [perp_t (j + 1 + 1) (by omega), pcD2_nab_apply, pderiv_eN (j + 1 + 1) n (by omega)]
        by_cases h2 : j + 1 + 1 ≤ n
        · simp only [h2, if_true]
          rw [smul_smul, pcD2_scal (j + 1)]
        · simp only [h2, if_false, smul_zero]
      rw [hz, hGj, hGj1]
      by_cases h2 : j + 1 + 1 ≤ n
      · simp only [if_pos h2]
        rw [zero_add, ← add_smul, show (-1 : ℚ) ^ j + (-1) ^ (j + 1) = 0 by ring, zero_smul,
          smul_zero]
      · simp only [if_neg h2, add_zero, smul_zero]

theorem perp_eN_hN (m n : ℕ) :
    perp (eN m) (hN n) = if m = 0 then hN n else if m = 1 ∧ 1 ≤ n then hN (n - 1) else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · simp [eN_zero]
      · rw [pcD2_perp_e1_h]
        simp
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 + 1 := ⟨m - 2, by omega⟩
      rw [if_neg (by omega : ¬ (j + 1 + 1 = 0)),
        if_neg (by omega : ¬ (j + 1 + 1 = 1 ∧ 1 ≤ n))]
      rw [eN_succ (j + 1), map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, perp_mul_apply]
      rw [pcD2_sum_fin (fun k => (-1 : ℚ) ^ k • perp (t (k + 1)) (perp (eN (j + 1 - k)) (hN n)))
        j]
      have hz : ∑ k ∈ Finset.range j,
          (-1 : ℚ) ^ k • perp (t (k + 1)) (perp (eN (j + 1 - k)) (hN n)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [ih (j + 1 - k) (by omega)]
        have h1 : ¬ (j + 1 - k = 0) := by omega
        have h2 : ¬ (j + 1 - k = 1 ∧ 1 ≤ n) := by omega
        rw [if_neg h1, if_neg h2, map_zero, smul_zero]
      have hGj : perp (t (j + 1)) (perp (eN (j + 1 - j)) (hN n)) =
          if j + 1 + 1 ≤ n then hN (n - (j + 1 + 1)) else 0 := by
        rw [show j + 1 - j = 1 by omega, pcD2_perp_e1_h]
        by_cases h1 : 1 ≤ n
        · rw [if_pos h1, perp_t (j + 1) (by omega), pcD2_nab_apply]
          have key := pderiv_hN (j + 1) (n - 1) (by omega)
          rw [key]
          by_cases h2 : j + 1 + 1 ≤ n
          · rw [if_pos (by omega : j + 1 ≤ n - 1), if_pos h2,
              show n - 1 - (j + 1) = n - (j + 1 + 1) by omega, smul_smul, pcD2_hinv j, one_smul]
          · rw [if_neg (by omega : ¬ (j + 1 ≤ n - 1)), if_neg h2, smul_zero]
        · have h2 : ¬ (j + 1 + 1 ≤ n) := by omega
          rw [if_neg h1, map_zero, if_neg h2]
      have hGj1 : perp (t (j + 1 + 1)) (perp (eN (j + 1 - (j + 1))) (hN n)) =
          if j + 1 + 1 ≤ n then hN (n - (j + 1 + 1)) else 0 := by
        rw [show j + 1 - (j + 1) = 0 by omega, eN_zero, map_one, Module.End.one_apply]
        rw [perp_t (j + 1 + 1) (by omega), pcD2_nab_apply, pderiv_hN (j + 1 + 1) n (by omega)]
        by_cases h2 : j + 1 + 1 ≤ n
        · simp only [h2, if_true]
          rw [smul_smul, pcD2_hinv (j + 1), one_smul]
        · simp only [h2, if_false, smul_zero]
      rw [hz, hGj, hGj1]
      by_cases h2 : j + 1 + 1 ≤ n
      · simp only [if_pos h2]
        rw [zero_add, ← add_smul, show (-1 : ℚ) ^ j + (-1) ^ (j + 1) = 0 by ring, zero_smul,
          smul_zero]
      · simp only [if_neg h2, add_zero, smul_zero]

end RingCSP.Rcsp.Pc
