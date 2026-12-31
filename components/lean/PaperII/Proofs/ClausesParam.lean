/-
Paper II, `thm:components-clauses`, exponent arithmetic: proof of
`PaperII.Batch2.ClausesParamM`. Does not depend on `TandonHyp`.

Informal proof (main.tex, "The parameter"): `λ = ⌈log₂ 2ℓ⌉` grows like `log ℓ`, so
`λ^{2k+2} ≤ ℓ` for large `S`. With `s` maximal subject to `s^{2k} λ^{2k-2} ≤ ℓ` (and `s ≤ ℓ`):
`s ≥ 1`; maximality gives `ℓ < (s+1)^{2k} λ^{2k-2} ≤ (2s)^{2k} λ^{2k-2}`; and `log₂(2s) ≤ λ`.
Each real inequality is checked after raising both sides to the power `2k`, writing
`ℓ = r^{2k}` and `λ = m^k` (`r = ℓ^{1/(2k)}`, `m = λ^{1/k}`).
-/
import PaperII.Spec.Batch2
import Mathlib.Analysis.SpecificLimits.Normed

namespace PaperII.Batch2.Proofs.ClausesParam

open PaperII PaperII.Batch2 Filter

/-- Polynomials are eventually below `2^x / 4`. -/
lemma four_pow_le_two_pow (p : ℕ) : ∃ N : ℕ, ∀ x ≥ N, 4 * x ^ p ≤ 2 ^ x := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt p (by norm_num : (1 : ℝ) < 2)
  have h' := h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h'
  refine ⟨N, fun x hx => ?_⟩
  have h1 := hN x hx
  have h2 : (0 : ℝ) < 2 ^ x := by positivity
  rw [div_lt_iff₀ h2] at h1
  have h3 : (4 * (x : ℝ) ^ p) ≤ 2 ^ x := by nlinarith
  exact_mod_cast h3

lemma one_le_ell (S : ℕ) : 1 ≤ ell S := by
  unfold ell
  exact Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))

lemma one_le_lam (S : ℕ) : 1 ≤ lam S := by
  unfold lam
  have := one_le_ell S
  exact Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))

/-- `λ^p ≤ ℓ` for large `S`. -/
lemma lam_pow_le (p : ℕ) : ∃ S0 : ℕ, ∀ S ≥ S0, lam S ^ p ≤ ell S := by
  obtain ⟨N, hN⟩ := four_pow_le_two_pow p
  refine ⟨2 ^ (2 ^ (N + 1)), fun S hS => ?_⟩
  have hl1 := one_le_ell S
  -- `λ ≥ N` once `ℓ ≥ 2^N`
  have hell : 2 ^ (N + 1) ≤ ell S := by
    unfold ell
    have : 2 ^ (N + 1) - 1 < Nat.clog 2 (S + 2) := by
      rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
      calc 2 ^ (2 ^ (N + 1) - 1) ≤ 2 ^ (2 ^ (N + 1)) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
        _ ≤ S := hS
        _ < S + 2 := by omega
    have : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow
    omega
  have hlam : N ≤ lam S := by
    unfold lam
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · omega
    have h7 : N - 1 < Nat.clog 2 (2 * ell S) := by
      rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
      calc 2 ^ (N - 1) ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ ell S := hell
        _ < 2 * ell S := by omega
    omega
  have h4 := hN (lam S) hlam
  have h5 : 2 ^ (lam S).pred < 2 * ell S := by
    unfold lam
    exact Nat.pow_pred_clog_lt_self 2 (by omega)
  have h6 : 2 ^ lam S = 2 * 2 ^ (lam S).pred := by
    have := one_le_lam S
    rw [← pow_succ']
    exact congrArg _ (Nat.succ_pred_eq_of_pos this).symm
  omega

section Real

variable {j : ℕ}

lemma root_pow {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : N ≠ 0) : (x ^ (1 / (N : ℝ))) ^ N = x := by
  rw [one_div]; exact Real.rpow_inv_natCast_pow hx hN

end Real

/-- **thm:components-clauses**, exponent arithmetic. -/
theorem clausesParamM : ClausesParamM := by
  intro k hk
  obtain ⟨S0, hS0⟩ := lam_pow_le (2 * k + 2)
  refine ⟨S0, fun S hS => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : 2 ≤ j := by omega
  -- natural-number facts
  set l := ell S with hl
  set la := lam S with hla
  set s := sParam (j + 1) S with hs
  have hlal : la ^ (2 * (j + 1) + 2) ≤ l := hS0 S hS
  have hl1 : 1 ≤ l := one_le_ell S
  have hla1 : 1 ≤ la := one_le_lam S
  have h22 : 2 * (j + 1) - 2 = 2 * j := by omega
  have hP1 : 1 ^ (2 * (j + 1)) * la ^ (2 * (j + 1) - 2) ≤ l := by
    rw [one_pow, one_mul, h22]
    exact le_trans (Nat.pow_le_pow_right hla1 (by omega)) hlal
  have hs1 : 1 ≤ s := Nat.le_findGreatest hl1 hP1
  have hsl : s ≤ l := Nat.findGreatest_le _
  have hPs : s ^ (2 * (j + 1)) * la ^ (2 * j) ≤ l := by
    have := Nat.findGreatest_spec (P := fun s => s ^ (2 * (j + 1)) * lam S ^ (2 * (j + 1) - 2) ≤ ell S)
      hl1 hP1
    rw [h22] at this
    exact this
  have hmax : s < l → l < (s + 1) ^ (2 * (j + 1)) * la ^ (2 * j) := by
    intro hlt
    have := Nat.findGreatest_is_greatest (P := fun s => s ^ (2 * (j + 1)) * lam S ^ (2 * (j + 1) - 2) ≤ ell S)
      (k := s + 1) (Nat.lt_succ_self _) hlt
    rw [h22] at this
    exact Nat.lt_of_not_le this
  -- the key bound for `S ≤ 2 s ψ`
  have hkey : l ≤ (2 * s) ^ (2 * (j + 1)) * la ^ (2 * j) := by
    rcases Nat.lt_or_ge s l with hlt | hge
    · refine le_trans (hmax hlt).le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    · have : s = l := le_antisymm hsl hge
      calc l = l * 1 := (mul_one l).symm
        _ ≤ (2 * s) ^ (2 * (j + 1)) * la ^ (2 * j) := by
          refine Nat.mul_le_mul ?_ (Nat.one_le_pow _ _ (by omega))
          calc l ≤ 2 * s := by omega
            _ = (2 * s) ^ 1 := (pow_one _).symm
            _ ≤ (2 * s) ^ (2 * (j + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨hlal, hs1, hsl, ?_⟩
  -- real-number part
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hlaR : (1 : ℝ) ≤ la := by exact_mod_cast hla1
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  set L := Real.logb 2 (2 * (s : ℝ)) with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by linarith)
  have hLla : L ≤ la := by
    have h2l : (2 * (l : ℝ)) ≤ 2 ^ la := by
      have := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * l)
      exact_mod_cast this
    have hslR : (s : ℝ) ≤ l := by exact_mod_cast hsl
    calc L ≤ Real.logb 2 (2 * (l : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      _ ≤ Real.logb 2 (2 ^ la) := Real.logb_le_logb_of_le (by norm_num) (by linarith) h2l
      _ = la := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  set r := (l : ℝ) ^ (1 / (2 * ((j + 1 : ℕ) : ℝ))) with hr
  set m := (la : ℝ) ^ (1 / ((j + 1 : ℕ) : ℝ)) with hm
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hm0 : 0 < m := Real.rpow_pos_of_pos (by linarith) _
  have hrpow : r ^ (2 * (j + 1)) = l := by
    have := root_pow (x := (l : ℝ)) (by linarith) (N := 2 * (j + 1)) (by omega)
    rw [hr]; push_cast at this ⊢; exact this
  have hmpow : m ^ (j + 1) = la := root_pow (by linarith) (by omega)
  have hsqrt : Real.sqrt l = r ^ (j + 1) := by
    rw [← hrpow, show 2 * (j + 1) = (j + 1) * 2 by ring, pow_mul]
    exact Real.sqrt_sq (by positivity)
  have hlam1k : (la : ℝ) ^ (1 - 1 / ((j + 1 : ℕ) : ℝ)) = m ^ j := by
    rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    field_simp
    ring
  have hpsi : psi (j + 1) S = S * m ^ j / r := by
    unfold psi
    rw [← hla, ← hl]
    rw [hlam1k, hr]
  have htau : tauHat S = S * (m ^ (j + 1)) ^ 2 / r ^ (j + 1) := by
    unfold tauHat
    rw [← hla, ← hl, hsqrt, hmpow]
  have hsimp : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [hpsi, htau, hsqrt]
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  -- core inequalities after taking powers
  have hm1 : 1 ≤ m := by
    by_contra h
    push Not at h
    have : m ^ (j + 1) < 1 := pow_lt_one₀ hm0.le h (by omega)
    rw [hmpow] at this; linarith
  have hr1 : 1 ≤ r := by
    by_contra h
    push Not at h
    have : r ^ (2 * (j + 1)) < 1 := pow_lt_one₀ hr0.le h (by omega)
    rw [hrpow] at this; linarith
  have hlaR' : (la : ℝ) ^ (2 * (j + 1) + 2) ≤ l := by exact_mod_cast hlal
  have hPsR : (s : ℝ) ^ (2 * (j + 1)) * (la : ℝ) ^ (2 * j) ≤ l := by exact_mod_cast hPs
  have hkeyR : (l : ℝ) ≤ (2 * s) ^ (2 * (j + 1)) * (la : ℝ) ^ (2 * j) := by exact_mod_cast hkey
  have hsL : (s * L) ≤ s * la := mul_le_mul_of_nonneg_left hLla (by linarith)
  have hsL0 : 0 ≤ s * L := mul_nonneg (by linarith) hL0
  -- (G4)  r ≤ 2 s m^j
  have g4 : r ≤ 2 * s * m ^ j := by
    refine (pow_le_pow_iff_left₀ hr0.le (by positivity) (show 2 * (j + 1) ≠ 0 by omega)).1 ?_
    have : (m ^ j) ^ (2 * (j + 1)) = (la : ℝ) ^ (2 * j) := by
      rw [← pow_mul, show j * (2 * (j + 1)) = (j + 1) * (2 * j) by ring, pow_mul, hmpow]
    rw [hrpow, mul_pow, this]
    exact hkeyR
  -- (G5)  (s L)^j ≤ r^(j+1)
  have g5 : (s * L) ^ j ≤ r ^ (j + 1) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 2 ≠ 0 by omega)).1 ?_
    rw [← pow_mul, ← pow_mul, show (j + 1) * 2 = 2 * (j + 1) by ring, hrpow]
    calc (s * L) ^ (j * 2) ≤ (s * la) ^ (j * 2) := pow_le_pow_left₀ hsL0 hsL _
      _ = (s : ℝ) ^ (2 * j) * (la : ℝ) ^ (2 * j) := by rw [mul_pow, mul_comm j 2]
      _ ≤ (s : ℝ) ^ (2 * (j + 1)) * (la : ℝ) ^ (2 * j) := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hsR (by omega)) (by positivity)
      _ ≤ l := hPsR
  -- (G6)  s L ≤ m r
  have g6 : s * L ≤ m * r := by
    refine (pow_le_pow_iff_left₀ hsL0 (by positivity) (show 2 * (j + 1) ≠ 0 by omega)).1 ?_
    rw [mul_pow m, hrpow, show 2 * (j + 1) = (j + 1) * 2 by ring, pow_mul m, hmpow]
    calc (s * L) ^ ((j + 1) * 2) ≤ (s * la) ^ ((j + 1) * 2) := pow_le_pow_left₀ hsL0 hsL _
      _ = ((s : ℝ) ^ (2 * (j + 1)) * (la : ℝ) ^ (2 * j)) * (la : ℝ) ^ 2 := by ring
      _ ≤ l * (la : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hPsR (by positivity)
      _ = (la : ℝ) ^ 2 * l := by ring
  -- (G7)  m^(j+2) ≤ r^j
  have g7 : m ^ (j + 2) ≤ r ^ j := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 2 * (j + 1) ≠ 0 by omega)).1 ?_
    rw [← pow_mul, ← pow_mul, show (j + 2) * (2 * (j + 1)) = (j + 1) * (2 * (j + 1) + 2) by ring,
      pow_mul, hmpow, show j * (2 * (j + 1)) = (2 * (j + 1)) * j by ring, pow_mul, hrpow]
    calc (la : ℝ) ^ (2 * (j + 1) + 2) ≤ l := hlaR'
      _ = (l : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (l : ℝ) ^ j := pow_le_pow_right₀ hlR (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- S ≤ 2 s ψ
    rw [show (2 : ℝ) * s * (S * m ^ j / r) = S * (2 * s * m ^ j) / r by ring, le_div_iff₀ hr0]
    exact mul_le_mul_of_nonneg_left g4 hS
  · exact g5
  · rw [div_le_div_iff₀ (by positivity) hr0]
    have : (s * L) ^ j * r ≤ m ^ j * r ^ (j + 1) := by
      calc (s * L) ^ j * r ≤ (m * r) ^ j * r :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsL0 g6 _) hr0.le
        _ = m ^ j * r ^ (j + 1) := by ring
    calc (S : ℝ) * (s * L) ^ j * r = S * ((s * L) ^ j * r) := by ring
      _ ≤ S * (m ^ j * r ^ (j + 1)) := mul_le_mul_of_nonneg_left this hS
      _ = S * m ^ j * r ^ (j + 1) := by ring
  · rw [div_le_div_iff₀ (by positivity) hr0]
    have : (m ^ (j + 1)) ^ 2 * r ≤ m ^ j * r ^ (j + 1) := by
      calc (m ^ (j + 1)) ^ 2 * r = m ^ j * (m ^ (j + 2) * r) := by ring
        _ ≤ m ^ j * (r ^ j * r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g7 hr0.le) (by positivity)
        _ = m ^ j * r ^ (j + 1) := by ring
    calc (S : ℝ) * (m ^ (j + 1)) ^ 2 * r = S * ((m ^ (j + 1)) ^ 2 * r) := by ring
      _ ≤ S * (m ^ j * r ^ (j + 1)) := mul_le_mul_of_nonneg_left this hS
      _ = S * m ^ j * r ^ (j + 1) := by ring

end PaperII.Batch2.Proofs.ClausesParam

#print axioms PaperII.Batch2.Proofs.ClausesParam.clausesParamM
