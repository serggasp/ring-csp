module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.LLen
public import RingCSP.Sparse2.LTopRuns

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

/-- `16 e t ≤ 2^{6(1 + log₂ t)}` for `t ≥ 1`. -/
private theorem LArith_base (t : ℝ) (ht : 1 ≤ t) :
    16 * Real.exp 1 * t ≤ (2 : ℝ) ^ (6 * (1 + Real.logb 2 t)) := by
  have hs : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) ht
  have h2 : (2 : ℝ) ^ (Real.logb 2 t) = t :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hexp : (2 : ℝ) ^ (6 * (1 + Real.logb 2 t)) = 64 * (2 : ℝ) ^ (6 * Real.logb 2 t) := by
    rw [show 6 * (1 + Real.logb 2 t) = 6 + 6 * Real.logb 2 t by ring, Real.rpow_add (by norm_num)]
    norm_num
  have h3 : (2 : ℝ) ^ (Real.logb 2 t) ≤ (2 : ℝ) ^ (6 * Real.logb 2 t) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have he : Real.exp 1 < 4 := by
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hc : 16 * Real.exp 1 ≤ 64 := by linarith
  rw [hexp]
  calc 16 * Real.exp 1 * t ≤ 64 * t := mul_le_mul_of_nonneg_right hc (by linarith)
    _ = 64 * (2 : ℝ) ^ (Real.logb 2 t) := by rw [h2]
    _ ≤ 64 * (2 : ℝ) ^ (6 * Real.logb 2 t) := by gcongr

/-- Powers of a bounded base: `x ≤ 2^r` gives `x^a ≤ 2^{r a}`. -/
private theorem LArith_pow_le (x : ℝ) (hx : 0 ≤ x) (r : ℝ) (h : x ≤ (2 : ℝ) ^ r) (a : ℕ) :
    x ^ a ≤ (2 : ℝ) ^ (r * a) := by
  calc x ^ a ≤ ((2 : ℝ) ^ r) ^ a := pow_le_pow_left₀ hx h a
    _ = (2 : ℝ) ^ (r * a) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

theorem LArith_le : ∃ C : ℕ, ∀ N a c : ℕ, 1 ≤ N → 1 ≤ a → a ≤ c →
    (((lopIdxList (lcOfIn N a c)).length + 4 ^ lMu N a + (N + 2) ^ 2 : ℕ) : ℝ) ≤
      C * (2 : ℝ) ^ (C * a * (1 + Real.logb 2 ((c : ℝ) / a))) * ((N : ℝ) + 2) ^ C := by
  refine ⟨64, fun N a c hN ha hac => ?_⟩
  have hok : LCtxOK (lcOfIn N a c) := LTopRuns_ok N a c hN ha hac
  have hL : ((lopListC (lcOfIn N a c)).length : ℝ) ≤
      16 * (N : ℝ) ^ 4 * (16 * Real.exp 1 * (c : ℝ) / a) ^ a := LLen_le (lcOfIn N a c) hok
  have hlen : (lopIdxList (lcOfIn N a c)).length = (lopListC (lcOfIn N a c)).length := by
    simp [lopListC]
  have hQ1 : lQ (lcOfIn N a c) = 4 ^ lMu N a := (LLen_Q (lcOfIn N a c) hok).1
  have hQ2 : lQ (lcOfIn N a c) ≤ 4 * N ^ 2 * 16 ^ a := (LLen_Q (lcOfIn N a c) hok).2
  have hQn : 4 ^ lMu N a ≤ 4 * N ^ 2 * 16 ^ a := by rw [← hQ1]; exact hQ2
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have ht1 : (1 : ℝ) ≤ (c : ℝ) / a := by
    rw [le_div_iff₀ ha']
    simp only [one_mul]
    exact_mod_cast hac
  have hs : 0 ≤ Real.logb 2 ((c : ℝ) / a) := Real.logb_nonneg (by norm_num) ht1
  -- the base term (16 e c/a)^a is at most M
  have hX : (16 * Real.exp 1 * (c : ℝ) / a) ^ a ≤
      (2 : ℝ) ^ (64 * (a : ℝ) * (1 + Real.logb 2 ((c : ℝ) / a))) := by
    have hb := LArith_base ((c : ℝ) / a) ht1
    rw [mul_div_assoc]
    have h1 := LArith_pow_le (16 * Real.exp 1 * ((c : ℝ) / a)) (by positivity)
      (6 * (1 + Real.logb 2 ((c : ℝ) / a))) hb a
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (by linarith : (0 : ℝ) ≤ 1 + Real.logb 2 ((c : ℝ) / a))]
  set M : ℝ := (2 : ℝ) ^ (64 * (a : ℝ) * (1 + Real.logb 2 ((c : ℝ) / a))) with hMdef
  have hM1 : 1 ≤ M := Real.one_le_rpow (by norm_num)
    (mul_nonneg (by positivity) (by linarith))
  have hM0 : 0 ≤ M := by linarith
  have h16a : (16 : ℝ) ^ a ≤ M := by
    have hbase16 : (16 : ℝ) ≤ 16 * Real.exp 1 * ((c : ℝ) / a) := by
      have h1 : (16 : ℝ) ≤ 16 * Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have h2 : 16 * Real.exp 1 ≤ 16 * Real.exp 1 * ((c : ℝ) / a) :=
        le_mul_of_one_le_right (by positivity) ht1
      linarith
    have : (16 : ℝ) ^ a ≤ (16 * Real.exp 1 * (c : ℝ) / a) ^ a := by
      rw [mul_div_assoc]
      exact pow_le_pow_left₀ (by norm_num) hbase16 a
    exact this.trans hX
  have hQr : (4 : ℝ) ^ lMu N a ≤ 4 * (N : ℝ) ^ 2 * M := by
    have hn : (4 : ℝ) ^ lMu N a ≤ 4 * (N : ℝ) ^ 2 * 16 ^ a := by exact_mod_cast hQn
    exact hn.trans (mul_le_mul_of_nonneg_left h16a (by positivity))
  have hLr : ((lopIdxList (lcOfIn N a c)).length : ℝ) ≤ 16 * (N : ℝ) ^ 4 * M := by
    rw [hlen]
    refine hL.trans ?_
    exact mul_le_mul_of_nonneg_left hX (by positivity)
  -- final polynomial bound with m = N + 2
  have hm1 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hnm : (N : ℝ) ≤ (N : ℝ) + 2 := by linarith
  have h4 : (N : ℝ) ^ 4 ≤ ((N : ℝ) + 2) ^ 64 :=
    (pow_le_pow_left₀ hn0 hnm 4).trans (pow_le_pow_right₀ hm1 (by norm_num))
  have h2 : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 2) ^ 64 :=
    (pow_le_pow_left₀ hn0 hnm 2).trans (pow_le_pow_right₀ hm1 (by norm_num))
  have hm2 : ((N : ℝ) + 2) ^ 2 ≤ ((N : ℝ) + 2) ^ 64 := pow_le_pow_right₀ hm1 (by norm_num)
  have hmM : ((N : ℝ) + 2) ^ 64 ≤ ((N : ℝ) + 2) ^ 64 * M :=
    le_mul_of_one_le_right (by positivity) hM1
  have hfin : ((lopIdxList (lcOfIn N a c)).length : ℝ) + (4 : ℝ) ^ lMu N a + ((N : ℝ) + 2) ^ 2 ≤
      64 * M * ((N : ℝ) + 2) ^ 64 := by
    have A1 : 16 * (N : ℝ) ^ 4 * M ≤ 16 * ((N : ℝ) + 2) ^ 64 * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM0
    have A2 : 4 * (N : ℝ) ^ 2 * M ≤ 4 * ((N : ℝ) + 2) ^ 64 * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM0
    nlinarith
  have hcast : (((lopIdxList (lcOfIn N a c)).length + 4 ^ lMu N a + (N + 2) ^ 2 : ℕ) : ℝ) =
      ((lopIdxList (lcOfIn N a c)).length : ℝ) + (4 : ℝ) ^ lMu N a + ((N : ℝ) + 2) ^ 2 := by
    push_cast
    ring
  rw [hcast]
  push_cast
  linarith [hfin]

end RingCSP.Sparse2
