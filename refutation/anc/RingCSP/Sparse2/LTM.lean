module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.LTopRuns
public import RingCSP.Sparse2.LArith
public import RingCSP.Sparse2.LLop
public import RingCSP.Sparse2.LLen
public import RingCSP.Sparse2.LSub
public import RingCSP.Sparse2.LMPolyT
public import RingCSP.WFree.BridgeW

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

/-- `size` of a number is its bit length (the `HasSize` instance of `ℕ`). -/
private theorem LTM_size_le (i N a c : ℕ) : size i ≤ (encNats [N, a, c, i]).length := by
  have h2 : (encNat i).length = 2 * Nat.size i + 1 := by
    unfold encNat
    rw [List.length_append, ← Nat.size_eq_bits_len]
    simp [List.length_flatMap]
    ring
  have h1 : (encNat i).length ≤ (encNats [N, a, c, i]).length := by
    unfold encNats
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    omega
  show Nat.size i + 1 ≤ _
  omega

private theorem LTM_pre (N a c i : ℕ) : lwPre (encNats [N, a, c, i]) = (N, a, c, i) := by
  simp [lwPre, RingCSP.Group3.decNats_encNats]

theorem LTM_main : LemLopsidedTM := by
  obtain ⟨C0, hC0⟩ := LTopRuns_core
  obtain ⟨C1, hC1⟩ := LArith_le
  obtain ⟨hPoly⟩ := LMPolyT_top
  have : IsPolyT lopWriteM := hPoly
  have hc₀ : (0 : ℝ) < (C1 : ℝ) + 1 := by positivity
  obtain ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, c', e', hinj, hTM⟩ :=
    RingCSP.WFree.io_bridge_space2 lopWriteM ((C1 : ℝ) + 1) hc₀
      (C0 * C1 * 2 ^ C1 + C0 * 2 ^ C0) (C0 + C1)
  refine ⟨Γ, i1, i2, i3, i4, TM, enc, max c' ⌈c₀'⌉₊, e', hinj, ?_⟩
  intro N a c hN ha hac
  have hok : LCtxOK (lcOfIn N a c) := LTopRuns_ok N a c hN ha hac
  refine ⟨(lopListC (lcOfIn N a c)).map List.toFinset, LSub_sub (lcOfIn N a c), ?_,
    LLop_lopsided (lcOfIn N a c) hok, ?_⟩
  · rw [List.length_map]
    exact LLen_le (lcOfIn N a c) hok
  intro i
  obtain ⟨T, S, hrun, hT0, hS0⟩ := hC0 N a c i hN ha hac
  have hpre := LTM_pre N a c i
  -- the machine runs as the core on the input
  have hmach : lopWriteM.Runs (encNats [N, a, c, i]) T S
      (optListWord ((lopListC (lcOfIn N a c))[i]?)) := by
    unfold lopWriteM
    apply Stepped.mapOut_runs
    apply Stepped.mapIn_runs
    rw [hpre]
    exact hrun
  have hw : optListWord ((lopListC (lcOfIn N a c))[i]?) =
      optListWord ((((lopListC (lcOfIn N a c)).map List.toFinset)[i]?).map
        fun g => g.sort (· ≤ ·)) := by
    rw [LSub_sort]
  -- the numerical facts
  have ht1 : (1 : ℝ) ≤ (c : ℝ) / a := by
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < a by omega) : (0 : ℝ) < a)]
    simp only [one_mul]
    exact_mod_cast hac
  have hlog : 0 ≤ Real.logb 2 ((c : ℝ) / a) := Real.logb_nonneg (by norm_num) ht1
  have hr0 : (0 : ℝ) ≤ (a : ℝ) * (1 + Real.logb 2 ((c : ℝ) / a)) := by positivity
  have hLe : (C1 : ℝ) * a * (1 + Real.logb 2 ((c : ℝ) / a)) ≤
      ((C1 : ℝ) + 1) * ((a : ℝ) * (1 + Real.logb 2 ((c : ℝ) / a))) := by
    nlinarith [hr0]
  have hceil : ⌈(2 : ℝ) ^ ((C1 : ℝ) * a * (1 + Real.logb 2 ((c : ℝ) / a)))⌉₊ ≤
      ⌈(2 : ℝ) ^ (((C1 : ℝ) + 1) * ((a : ℝ) * (1 + Real.logb 2 ((c : ℝ) / a))))⌉₊ :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) hLe)
  -- the bound on the number of steps
  have hQr : ((lopIdxList (lcOfIn N a c)).length + 4 ^ lMu N a + (N + 2) ^ 2 : ℕ) ≤
      C1 * ⌈(2 : ℝ) ^ ((C1 : ℝ) * a * (1 + Real.logb 2 ((c : ℝ) / a)))⌉₊ * (N + 2) ^ C1 := by
    have h1 := hC1 N a c hN ha hac
    have h2 : (2 : ℝ) ^ ((C1 : ℝ) * a * (1 + Real.logb 2 ((c : ℝ) / a))) ≤
        (⌈(2 : ℝ) ^ ((C1 : ℝ) * a * (1 + Real.logb 2 ((c : ℝ) / a)))⌉₊ : ℝ) := Nat.le_ceil _
    have h : (((lopIdxList (lcOfIn N a c)).length + 4 ^ lMu N a + (N + 2) ^ 2 : ℕ) : ℝ) ≤
        ((C1 * ⌈(2 : ℝ) ^ ((C1 : ℝ) * a * (1 + Real.logb 2 ((c : ℝ) / a)))⌉₊ * (N + 2) ^ C1 : ℕ) : ℝ) := by
      push_cast at h1 ⊢
      calc _ ≤ (C1 : ℝ) * (2 : ℝ) ^ ((C1 : ℝ) * a * (1 + Real.logb 2 ((c : ℝ) / a))) *
            ((N : ℝ) + 2) ^ C1 := h1
        _ ≤ (C1 : ℝ) * (⌈(2 : ℝ) ^ ((C1 : ℝ) * a * (1 + Real.logb 2 ((c : ℝ) / a)))⌉₊ : ℝ) *
            ((N : ℝ) + 2) ^ C1 := by gcongr
    exact_mod_cast h
  -- the bridge hypotheses
  set P : ℕ := N + c + (encNats [N, a, c, i]).length with hPdef
  have hNP : N + 2 ≤ 2 * (P + 1) := by omega
  have hsz := LTM_size_le i N a c
  have hT : T ≤ (C0 * C1 * 2 ^ C1 + C0 * 2 ^ C0) *
      ⌈(2 : ℝ) ^ (((C1 : ℝ) + 1) * ((a : ℝ) * (1 + Real.logb 2 ((c : ℝ) / a))))⌉₊ * (P + 1) ^ (C0 + C1) := by
    have hPe : (P + 1) ^ C1 ≤ (P + 1) ^ (C0 + C1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hNe : (N + 2) ^ C1 ≤ 2 ^ C1 * (P + 1) ^ C1 := by
      calc (N + 2) ^ C1 ≤ (2 * (P + 1)) ^ C1 := Nat.pow_le_pow_left hNP C1
        _ = 2 ^ C1 * (P + 1) ^ C1 := mul_pow 2 (P + 1) C1
    calc T ≤ C0 * ((lopIdxList (lcOfIn N a c)).length + 4 ^ lMu N a + (N + 2) ^ 2) := hT0
      _ ≤ C0 * (C1 * ⌈(2 : ℝ) ^ ((C1 : ℝ) * a * (1 + Real.logb 2 ((c : ℝ) / a)))⌉₊ * (N + 2) ^ C1) := by
          gcongr
      _ ≤ C0 * (C1 * ⌈(2 : ℝ) ^ (((C1 : ℝ) + 1) * ((a : ℝ) * (1 + Real.logb 2 ((c : ℝ) / a))))⌉₊ *
            (2 ^ C1 * (P + 1) ^ C1)) := by
          gcongr
      _ = (C0 * C1 * 2 ^ C1) * ⌈(2 : ℝ) ^ (((C1 : ℝ) + 1) * ((a : ℝ) * (1 + Real.logb 2 ((c : ℝ) / a))))⌉₊ *
            (P + 1) ^ C1 := by ring
      _ ≤ (C0 * C1 * 2 ^ C1 + C0 * 2 ^ C0) *
            ⌈(2 : ℝ) ^ (((C1 : ℝ) + 1) * ((a : ℝ) * (1 + Real.logb 2 ((c : ℝ) / a))))⌉₊ *
            (P + 1) ^ (C0 + C1) := by
          gcongr
          exact Nat.le_add_right _ _
  have hS : S ≤ (C0 * C1 * 2 ^ C1 + C0 * 2 ^ C0) * (P + 1) ^ (C0 + C1) := by
    have hb : N + c + size i + 2 ≤ 2 * (P + 1) := by omega
    have hPe : (P + 1) ^ C0 ≤ (P + 1) ^ (C0 + C1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc S ≤ C0 * (N + c + size i + 2) ^ C0 := hS0
      _ ≤ C0 * (2 * (P + 1)) ^ C0 := by gcongr
      _ = C0 * 2 ^ C0 * (P + 1) ^ C0 := by rw [mul_pow]; ring
      _ ≤ C0 * 2 ^ C0 * (P + 1) ^ (C0 + C1) := by gcongr
      _ ≤ (C0 * C1 * 2 ^ C1 + C0 * 2 ^ C0) * (P + 1) ^ (C0 + C1) := by
          gcongr
          exact Nat.le_add_left _ _
  have hfin := hTM (encNats [N, a, c, i]) (optListWord ((lopListC (lcOfIn N a c))[i]?))
    ((a : ℝ) * (1 + Real.logb 2 ((c : ℝ) / a))) P P T S hr0
    (by omega) le_rfl hmach hT hS
  rw [← hw]
  have hK1 : c₀' ≤ ((max c' ⌈c₀'⌉₊ : ℕ) : ℝ) :=
    le_trans (Nat.le_ceil c₀') (by exact_mod_cast le_max_right _ _)
  have hcK : c' ≤ max c' ⌈c₀'⌉₊ := le_max_left _ _
  have hr' : c₀' * ((a : ℝ) * (1 + Real.logb 2 ((c : ℝ) / a))) ≤
      ((max c' ⌈c₀'⌉₊ : ℕ) : ℝ) * a * (1 + Real.logb 2 ((c : ℝ) / a)) := by
    calc c₀' * ((a : ℝ) * (1 + Real.logb 2 ((c : ℝ) / a)))
        ≤ ((max c' ⌈c₀'⌉₊ : ℕ) : ℝ) * ((a : ℝ) * (1 + Real.logb 2 ((c : ℝ) / a))) :=
          mul_le_mul_of_nonneg_right hK1 hr0
      _ = ((max c' ⌈c₀'⌉₊ : ℕ) : ℝ) * a * (1 + Real.logb 2 ((c : ℝ) / a)) := by ring
  have hceil' : ⌈(2 : ℝ) ^ (c₀' * ((a : ℝ) * (1 + Real.logb 2 ((c : ℝ) / a))))⌉₊ ≤
      ⌈(2 : ℝ) ^ (((max c' ⌈c₀'⌉₊ : ℕ) : ℝ) * a * (1 + Real.logb 2 ((c : ℝ) / a)))⌉₊ :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr')
  refine RingCSP.Space2.OutputsWithinTimeSpace.mono hfin ?_ ?_
  · exact Nat.mul_le_mul (Nat.mul_le_mul hcK hceil') le_rfl
  · exact Nat.mul_le_mul_right _ hcK

end RingCSP.Sparse2
