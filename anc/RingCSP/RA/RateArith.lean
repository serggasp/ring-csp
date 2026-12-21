module

public import RingCSP.RA.RADefs
public import MinOfBounds.Defs

@[expose] public section

namespace RingCSP.RA

private lemma RateArith_key (x M : ℕ) (hx : 2 ≤ x) (hxM : x ≤ M) :
    (x : ℝ) / Real.sqrt (Real.logb 2 x) ≤ 2 * M / Real.sqrt (Real.logb 2 M) := by
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hxM' : (x : ℝ) ≤ M := by exact_mod_cast hxM
  have hlx : 1 ≤ Real.logb 2 (x : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hx'
  have hL : 1 ≤ Real.logb 2 (M : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hx'.trans hxM'
  have hLM : Real.logb 2 (M : ℝ) ≤ M := by
    have h1 : (M : ℝ) < 2 ^ M := by exact_mod_cast Nat.lt_two_pow_self
    have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (by linarith) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h2
    linarith
  -- main squared inequality
  have hsq : (x : ℝ) ^ 2 * Real.logb 2 M ≤ 4 * (M : ℝ) ^ 2 * Real.logb 2 x := by
    by_cases hc : (M : ℝ) ≤ (x : ℝ) ^ 2
    · have h2 : Real.logb 2 (M : ℝ) ≤ 2 * Real.logb 2 x := by
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hc
        rw [Real.logb_pow] at this; push_cast at this; linarith
      have hx2 : (x : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
      nlinarith
    · push Not at hc
      nlinarith
  have hsL : 0 < Real.sqrt (Real.logb 2 (M : ℝ)) := Real.sqrt_pos.2 (by linarith)
  have hsx : 0 < Real.sqrt (Real.logb 2 (x : ℝ)) := Real.sqrt_pos.2 (by linarith)
  rw [div_le_div_iff₀ hsx hsL]
  have hA : 0 ≤ (x : ℝ) * Real.sqrt (Real.logb 2 (M : ℝ)) := by positivity
  have hB : 0 ≤ 2 * (M : ℝ) * Real.sqrt (Real.logb 2 (x : ℝ)) := by positivity
  rw [← pow_le_pow_iff_left₀ hA hB two_ne_zero]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  nlinarith

theorem timeM_le (C k k' m m' : ℕ) (hk : k' ≤ k) (hm2 : 2 ≤ m') (hm : m' ≤ m + 2) :
    (MinOfBounds.timeM C k' m' : ℝ) ≤
      (2 : ℝ) ^ (4 * C * k) *
        (2 : ℝ) ^ ((2 * C : ℝ) * k * m / Real.sqrt (Real.logb 2 (2 + m))) := by
  have hkey := RateArith_key m' (m + 2) hm2 hm
  have hL1 : 1 ≤ Real.logb 2 ((2 + m : ℕ) : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; push_cast; simp
  have hcast : (((m + 2 : ℕ)) : ℝ) = 2 + (m : ℝ) := by push_cast; ring
  have hcast2 : (((2 + m : ℕ)) : ℝ) = 2 + (m : ℝ) := by push_cast; ring
  rw [hcast] at hkey
  rw [hcast2] at hL1
  set L := Real.logb 2 (2 + (m : ℝ))
  have hsL1 : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hL1
  have hsL : 0 < Real.sqrt L := by linarith
  have hb : (m' : ℝ) / Real.sqrt (Real.logb 2 m') ≤ 4 + 2 * m / Real.sqrt L := by
    refine hkey.trans ?_
    have h4 : 2 * 2 / Real.sqrt L ≤ 4 := by rw [div_le_iff₀ hsL]; nlinarith
    rw [mul_add, add_div]
    linarith
  have hnn : 0 ≤ (m' : ℝ) / Real.sqrt (Real.logb 2 m') := by positivity
  have hk' : (k' : ℝ) ≤ k := by exact_mod_cast hk
  have hexp : (C : ℝ) * MainTheoremForms.expM k' m' ≤
      (4 * C * k : ℕ) + (2 * C : ℝ) * k * m / Real.sqrt L := by
    unfold MainTheoremForms.expM MainTheoremForms.lg
    have hC : (0 : ℝ) ≤ C := by positivity
    calc (C : ℝ) * (k' * m' / Real.sqrt (Real.logb 2 m'))
        = (C * k') * ((m' : ℝ) / Real.sqrt (Real.logb 2 m')) := by ring
      _ ≤ (C * k) * (4 + 2 * m / Real.sqrt L) := by
        apply mul_le_mul (by gcongr) hb hnn (by positivity)
      _ = _ := by push_cast; ring
  unfold MinOfBounds.timeM
  refine (Nat.floor_le (by positivity)).trans ?_
  rw [← Real.rpow_natCast (2 : ℝ) (4 * C * k), ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

end RingCSP.RA
