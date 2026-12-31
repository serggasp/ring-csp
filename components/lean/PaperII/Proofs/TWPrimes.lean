/-
Proof of `TWPrimesM` (thm:tandon-width, Chinese remaindering). The prime bound uses Chebyshev's
lower bound `n log 2 ≤ ψ(n) ≤ π(n) log n` (Mathlib, `n ≥ 7`) at `n = (P+2)²` together with
`log m ≤ 2 log 2 + m/4 - 1`. Does not depend on `TandonHyp`.
-/
import PaperII.Spec.Batch5

namespace PaperII.Batch5
namespace TWPrimesProof

open Real

/-- The product of the first `P` primes is at least `2^P`. -/
lemma two_pow_le_prod (P : ℕ) : 2 ^ P ≤ ∏ i ∈ Finset.range P, Nat.nth Nat.Prime i := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact Nat.mul_le_mul ih (Nat.prime_nth_prime P).two_le

/-- `log m ≤ 2 log 2 + m/4 - 1` for `m > 0`. -/
lemma log_le_aux {m : ℝ} (hm : 0 < m) : log m ≤ 2 * log 2 + m / 4 - 1 := by
  have h := Real.log_le_sub_one_of_pos (x := m / 4) (by positivity)
  rw [Real.log_div hm.ne' (by norm_num)] at h
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

/-- `π((P+2)²) ≥ P + 1` for `P ≥ 1`. -/
lemma primeCounting_ge (P : ℕ) (hP : 1 ≤ P) : P + 1 ≤ Nat.primeCounting ((P + 2) ^ 2) := by
  set m : ℕ := P + 2 with hmdef
  have hn7 : 7 ≤ m ^ 2 := by nlinarith
  have h1 := Chebyshev.psi_ge_of_seven_le hn7
  have h2 := Chebyshev.psi_le_primeCounting_mul_log (m ^ 2)
  have hmR : (3 : ℝ) ≤ m := by rw [hmdef]; push_cast; linarith [(by exact_mod_cast hP : (1:ℝ) ≤ P)]
  have hlogm : 0 < log (m : ℝ) := Real.log_pos (by linarith)
  have hlogn : log ((m ^ 2 : ℕ) : ℝ) = 2 * log m := by push_cast; rw [Real.log_pow]; norm_num
  rw [hlogn] at h2
  have hl := Real.log_two_gt_d9
  have hla := log_le_aux (m := (m : ℝ)) (by linarith)
  -- `m² log 2 ≥ 2 (m - 1) log m`
  have key : 2 * ((m : ℝ) - 1) * log m ≤ (m : ℝ) ^ 2 * log 2 := by
    have : 2 * ((m : ℝ) - 1) * log m ≤ 2 * ((m : ℝ) - 1) * (2 * log 2 + m / 4 - 1) :=
      mul_le_mul_of_nonneg_left hla (by linarith)
    nlinarith [sq_nonneg ((m : ℝ) - 2)]
  have hc : ((m ^ 2 : ℕ) : ℝ) * log 2 = (m : ℝ) ^ 2 * log 2 := by push_cast; ring
  have : ((m : ℝ) - 1) * (2 * log m) ≤ (Nat.primeCounting (m ^ 2) : ℝ) * (2 * log m) := by
    nlinarith
  have h3 : (m : ℝ) - 1 ≤ Nat.primeCounting (m ^ 2) :=
    le_of_mul_le_mul_right this (by linarith)
  have : ((P + 1 : ℕ) : ℝ) ≤ Nat.primeCounting (m ^ 2) := by
    rw [hmdef] at h3; push_cast at h3 ⊢; linarith
  exact_mod_cast this

/-- The `P`-th prime (from `0`) is at most `(P + 2)²`. -/
lemma nth_prime_le (P : ℕ) : Nat.nth Nat.Prime P ≤ (P + 2) ^ 2 := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp [Nat.nth_prime_zero_eq_two]
  by_contra h
  push Not at h
  have h1 := primeCounting_ge P hP
  have hmono := Nat.monotone_primeCounting' (Nat.succ_le_of_lt h)
  rw [Nat.primeCounting'_nth_eq] at hmono
  rw [Nat.primeCounting_eq_primeCounting'_succ] at h1
  simp only [Nat.succ_eq_add_one] at hmono
  omega

/-- Chinese remaindering: residues modulo a set of primes determine an integer of absolute value
below half their product. -/
lemma crt_unique (ps : Finset ℕ) (z z' : ℤ) (hp : ∀ p ∈ ps, p.Prime)
    (hz : 2 * |z| < ∏ p ∈ ps, (p : ℤ)) (hz' : 2 * |z'| < ∏ p ∈ ps, (p : ℤ))
    (hc : ∀ p ∈ ps, z ≡ z' [ZMOD p]) : z = z' := by
  have hdvd : (∏ p ∈ ps, (p : ℤ)) ∣ z - z' := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hps => ?_
    · intro p hps q hqs hpq
      have := (Nat.coprime_primes (hp p hps) (hp q hqs)).mpr hpq
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using this)
    · exact Int.ModEq.dvd (hc p hps).symm
  obtain ⟨k, hk⟩ := hdvd
  by_contra hne
  have hk0 : k ≠ 0 := by rintro rfl; apply hne; linarith
  have hprod : 0 < ∏ p ∈ ps, (p : ℤ) :=
    Finset.prod_pos fun p hps => by exact_mod_cast (hp p hps).pos
  have habs : |z - z'| = (∏ p ∈ ps, (p : ℤ)) * |k| := by
    rw [hk, abs_mul, abs_of_pos hprod]
  have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
  have : |z - z'| ≤ |z| + |z'| := abs_sub _ _
  nlinarith

end TWPrimesProof

open TWPrimesProof in
theorem twPrimesM : TWPrimesM :=
  ⟨two_pow_le_prod, nth_prime_le, crt_unique⟩

end PaperII.Batch5

#print axioms PaperII.Batch5.twPrimesM
