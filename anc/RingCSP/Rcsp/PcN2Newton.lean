module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcN1Homog

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma pcN2_rec_sum (f : ℕ → V) (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        (if p.1 = 0 then (0 : V) else t p.1) * f p.2 =
      ∑ k : Fin (n + 1), t (k + 1) * f (n - k) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (if i = 0 then (0 : V) else t i) * f j),
    Finset.sum_range_succ', Fin.sum_univ_eq_sum_range (fun k => t (k + 1) * f (n - k))]
  simp only [Nat.succ_ne_zero, ite_false, ite_true, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 2
  omega

private lemma pcN2_H (n : ℕ) :
    (n : ℚ) • hN n = PowerSeries.coeff n
      ((PowerSeries.mk fun k => if k = 0 then (0 : V) else t k) * PowerSeries.mk hN) := by
  rw [PowerSeries.coeff_mul]
  cases n with
  | zero => simp
  | succ m =>
    simp only [PowerSeries.coeff_mk]
    rw [pcN2_rec_sum hN m, hN_succ, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ (by positivity), one_smul]

private lemma pcN2_E (n : ℕ) :
    (n : ℚ) • ((-1 : ℚ) ^ n • eN n) = - PowerSeries.coeff n
      ((PowerSeries.mk fun k => if k = 0 then (0 : V) else t k) *
        PowerSeries.mk fun k => (-1 : ℚ) ^ k • eN k) := by
  rw [PowerSeries.coeff_mul]
  cases n with
  | zero => simp
  | succ m =>
    simp only [PowerSeries.coeff_mk]
    rw [pcN2_rec_sum (fun k => (-1 : ℚ) ^ k • eN k) m, eN_succ, smul_smul, smul_smul,
      show ((m + 1 : ℕ) : ℚ) * (-1) ^ (m + 1) * ((m : ℚ) + 1)⁻¹ = (-1) ^ (m + 1) by
        push_cast; field_simp, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.2
    rw [mul_smul_comm, smul_smul, ← neg_smul]
    congr 1
    generalize (k : ℕ) = j at hk ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show j + d - j = d by omega, pow_succ, pow_add]
    have : ((-1 : ℚ) ^ j) * (-1) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (-(-1 : ℚ) ^ d) * this

theorem newton_eh (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), ((-1 : ℚ) ^ k) • (eN k * hN (n - k)) = 0 := by
  set P : PowerSeries V := PowerSeries.mk fun k => if k = 0 then (0 : V) else t k
  set H : PowerSeries V := PowerSeries.mk hN
  set E : PowerSeries V := PowerSeries.mk fun k => (-1 : ℚ) ^ k • eN k
  have key : (n : ℚ) • PowerSeries.coeff n (E * H) =
      - PowerSeries.coeff n ((P * E) * H) + PowerSeries.coeff n (E * (P * H)) := by
    rw [PowerSeries.coeff_mul n E H, PowerSeries.coeff_mul n (P * E) H,
      PowerSeries.coeff_mul n E (P * H), Finset.smul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hn' : (n : ℚ) = p.1 + p.2 := by rw [← hp]; push_cast; ring
    rw [hn', add_smul, ← smul_mul_assoc, ← mul_smul_comm]
    simp only [E, H, P, PowerSeries.coeff_mk]
    rw [pcN2_E, pcN2_H, neg_mul]
  have hc : (n : ℚ) • PowerSeries.coeff n (E * H) = 0 := by
    rw [key, mul_comm E (P * H), mul_assoc, mul_comm E H, mul_assoc, neg_add_cancel]
  rw [smul_eq_zero] at hc
  rcases hc with hc | hc
  · exact absurd hc (by exact_mod_cast (show n ≠ 0 by omega))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i E * PowerSeries.coeff j H)] at hc
  simpa [E, H, PowerSeries.coeff_mk, smul_mul_assoc] using hc

end RingCSP.Rcsp.Pc
