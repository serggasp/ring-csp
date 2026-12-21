module

public import RingCSP.SpecLastB
public import RingCSP.LastB.SosReps
public import RingCSP.LastB.SosOdd
public import RingCSP.LastB.SosSqrt
public import RingCSP.LastB.SosEps
public import RingCSP.SumSq3.Final
public import RingCSP.A3.SqComplex

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem remSosConstant : RemSosConstant := by
  obtain ⟨C, _, h⟩ := RingCSP.SumSq3.thm_sum_squares_polylog3
  refine ⟨max C 1, le_max_right C 1, fun lam hlam => ?_⟩
  obtain ⟨r, F, F', hid, hr⟩ := h lam hlam
  refine ⟨r, F, F', hid, ?_⟩
  have ha : (0 : ℝ) ≤ (2 : ℝ) ^ (Real.sqrt 2 * lam) := by positivity
  have hb : (0 : ℝ) ≤ ((lam : ℝ) + 2) ^ (1 + 2 * Real.sqrt 2) := by positivity
  exact le_trans hr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1) ha) hb)

theorem sigmaC_le {N r : ℕ} {F F' : Fin r → Fin N → Fin N → ℤ} (h : SosIdentity N r F F') :
    sigmaF ℂ N ≤ 2 * r := by
  obtain ⟨G, hG⟩ := RingCSP.A3.sos_complex N r F F' h
  exact sigmaF_le (K := ℂ) ⟨G, hG⟩

theorem remSosComplexEps : RemSosComplexEps := by
  intro C hC hP lam hlam
  obtain ⟨r, F, F', hid, hr⟩ := hP lam hlam
  have h1 : (sigmaF ℂ (2 ^ lam) : ℝ) ≤ 2 * (r : ℝ) := by
    have := sigmaC_le hid
    exact_mod_cast this
  have h2 := sos_eps_identity C hC lam hlam
  calc (sigmaF ℂ (2 ^ lam) : ℝ) ≤ 2 * (r : ℝ) := h1
    _ ≤ 2 * (C * (2 : ℝ) ^ (Real.sqrt 2 * lam) * ((lam : ℝ) + 2) ^ (1 + 2 * Real.sqrt 2)) := by
        linarith
    _ = ((2 ^ lam : ℕ) : ℝ) ^ (Real.sqrt 2 + epsSos C lam) := h2

theorem remSumSquaresPack : RemSumSquaresPack := by
  obtain ⟨C, hC1, hP⟩ := remSosConstant
  refine ⟨C, hC1, hP, fun lam hlam => ?_⟩
  obtain ⟨r, F, F', hid, hr⟩ := hP lam hlam
  refine ⟨r, ⟨F, F', hid⟩, hr, sigmaC_le hid,
    remSosComplexEps C hC1 hP lam hlam, fun K _ => remSosBeta (2 ^ lam) r F F' hid K, ?_, ?_⟩
  · intro K _ p _ hp h2
    exact ⟨remSosSigmaOdd K p hp h2 (2 ^ lam),
      Nat.mul_le_mul le_rfl (remSosBeta (2 ^ lam) r F F' hid K)⟩
  · intro K _ hK hi
    exact remSosSqrtNegOne (2 ^ lam) r F F' hid K hK hi

end RingCSP.LastB
