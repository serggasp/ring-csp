module

public import RingCSP.Steps.BitsDefs
public import RingCSP.Steps.S14BitsDual
public import RingCSP.Rcsp.PcD0Hall
public import RingCSP.Rcsp.PcBt1L1
public import RingCSP.Rcsp.PcBt3Gram

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

private theorem S15_fact_le (E : ℕ) : E.factorial ≤ 2 ^ (E * E) := by
  calc E.factorial ≤ E ^ E := Nat.factorial_le_pow E
    _ ≤ (2 ^ E) ^ E := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le E
    _ = 2 ^ (E * E) := by rw [← pow_mul]

private theorem S15_exp_le (c E : ℕ) :
    E * E + (E + 1) ^ c ≤ (E + 1) ^ (max c 2 + 1) := by
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · simp
  · have h2 : E * E ≤ (E + 1) ^ (max c 2) := by
      calc E * E ≤ (E + 1) * (E + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (E + 1) ^ 2 := by ring
        _ ≤ (E + 1) ^ (max c 2) := Nat.pow_le_pow_right (by omega) (le_max_right c 2)
    have h3 : (E + 1) ^ c ≤ (E + 1) ^ (max c 2) :=
      Nat.pow_le_pow_right (by omega) (le_max_left c 2)
    have h4 : 2 * (E + 1) ^ (max c 2) ≤ (E + 1) ^ (max c 2 + 1) := by
      rw [pow_succ]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

theorem bits_coordE : ∃ c : ℕ, ∀ (E : ℕ) (ν : Nat.Partition E) (v : V), v ∈ VE E →
    |coordE E ν v| ≤ 2 ^ ((E + 1) ^ c) * l1 v := by
  classical
  obtain ⟨c1, hc1⟩ := bits_dualF
  refine ⟨max c1 2 + 1, fun E ν v _ => ?_⟩
  have hw : wcomp E v ∈ VE E := by
    unfold wcomp VE
    rw [mem_weightedHomogeneousSubmodule]
    exact weightedHomogeneousComponent_isWeightedHomogeneous E v
  rw [coordE_eq_hall]
  refine (abs_hall_le E (dualF_mem_VE E ν) hw).trans ?_
  have hf : l1 (dualF E ν) ≤ 2 ^ ((E + 1) ^ c1) := hc1 E ν
  have hg : l1 (wcomp E v) ≤ l1 v := l1_wcomp_le E v
  have hfac : (E.factorial : ℚ) ≤ 2 ^ (E * E) := by exact_mod_cast S15_fact_le E
  have hfn : (0 : ℚ) ≤ l1 (dualF E ν) := l1_nonneg _
  have hgn : (0 : ℚ) ≤ l1 (wcomp E v) := l1_nonneg _
  calc (E.factorial : ℚ) * l1 (dualF E ν) * l1 (wcomp E v)
      ≤ 2 ^ (E * E) * 2 ^ ((E + 1) ^ c1) * l1 v :=
        mul_le_mul (mul_le_mul hfac hf hfn (by positivity)) hg hgn (by positivity)
    _ = 2 ^ (E * E + (E + 1) ^ c1) * l1 v := by rw [pow_add]
    _ ≤ 2 ^ ((E + 1) ^ (max c1 2 + 1)) * l1 v :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (S15_exp_le c1 E)) (l1_nonneg v)

end RingCSP.Steps
