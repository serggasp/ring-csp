module

public import RingCSP.Sparse2.PSDefs
public import RingCSP.Sparse2.PSTop
public import RingCSP.Sparse2.PSCover
public import RingCSP.Sparse2.PSArith
public import RingCSP.Sparse2.PSDecode
public import RingCSP.Sparse2.PSPolyT
public import RingCSP.WFree.BridgeW
public import RingCSP.Space2.Determ
public import RingCSP.Sparse2.PPTM

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont

/-- The length of the input word. -/
theorem PSTM_len (d j ρ i : ℕ) (I : SPInst) :
    I.n + size ((I.n, I.W, I.sets, I.wt) : PI) + size d + size j + size ρ + size i + 2 ≤
      6 * (I.n + (encNats (d :: j :: ρ :: i :: I.nats)).length + 1) := by
  have hsplit : (encNats (d :: j :: ρ :: i :: I.nats)).length =
      (encNat d).length + (encNat j).length + (encNat ρ).length + (encNat i).length +
        (encNats I.nats).length := by
    simp only [encNats, List.flatMap_cons, List.length_append]
    omega
  have hA := PPTM_size_tI I
  have hB := PPTM_size_nats I.nats
  have hD := PPTM_size_nat_le_len d
  have hJ := PPTM_size_nat_le_len j
  have hR := PPTM_size_nat_le_len ρ
  have hI := PPTM_size_nat_le_len i
  omega

/-- No `j`-packing when `j > m`. -/
theorem PSTM_nopack (I : SPInst) (j : ℕ) (hj : I.m < j) (F : Finset ℕ)
    (hF : I.IsPackIn (Finset.Icc 1 I.n) F) : F.card ≠ j := by
  have hsub : F ⊆ Finset.range I.m := fun x hx => Finset.mem_range.2 (hF.1 x hx).1
  have := Finset.card_le_card hsub
  simp only [Finset.card_range] at this
  omega

theorem PSTM_toSP (I : SPInst) : toSP ((I.n, I.W, I.sets, I.wt) : PI) = I := rfl

set_option maxHeartbeats 4000000 in
theorem PSTM_main : PropPackingSparsifyTM := by
  obtain ⟨hP⟩ := PSPolyT_top
  have : IsPolyT psTopM := hP
  obtain ⟨C0, hC0⟩ := PSTop_runs
  obtain ⟨Cout, hCout⟩ := PSArith_out
  obtain ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, c', e', hinj, hbr⟩ :=
    RingCSP.WFree.io_bridge_space2 psTopM 1 one_pos (C0 * 6 ^ C0 + C0) C0
  refine ⟨max (c₀' * C0) (max 21 (Cout : ℝ)), by positivity, Γ, i1, i2, i3, i4, TM, enc,
    c' + Cout, e' + Cout, hinj, ?_⟩
  intro d j ρ I hd hρ hI hlog hj
  set c₀ : ℝ := max (c₀' * C0) (max 21 (Cout : ℝ)) with hc₀
  set L : ℝ := Real.logb 2 ((j : ℝ) / ρ) with hL
  have hr2 : (2 : ℝ) ≤ (j : ℝ) / ρ := PSArith_r2 j ρ hρ hj
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by linarith)
  have hdρL : 0 ≤ (d : ℝ) * ρ * L := by positivity
  have hc21 : (21 : ℝ) ≤ c₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hcO : (Cout : ℝ) ≤ c₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hcB : c₀' * C0 ≤ c₀ := le_max_left _ _
  -- `2^{a dρL} ≤ ⌈2^{c₀ dρL}⌉` for `a ≤ c₀`
  have hceil : ∀ a : ℝ, a ≤ c₀ → (2 : ℝ) ^ (a * d * ρ * L) ≤ ⌈(2 : ℝ) ^ (c₀ * d * ρ * L)⌉₊ := by
    intro a ha
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (Nat.le_ceil _)
    have := mul_le_mul_of_nonneg_right ha hdρL
    nlinarith
  set out : List (List ℕ) :=
    if I.sets.length < j then [] else psList (psDv d j ρ (I.n, I.W, I.sets, I.wt)) with hout
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · -- the number of listed sets
    by_cases hjm : j ≤ I.m
    · have hnot : ¬ I.sets.length < j := by unfold SPInst.m at hjm; omega
      have hok := PSTop_ok d j ρ I hd hρ hI hj hjm
      have hn : 1 ≤ I.n := PSTop_n_pos I d j ρ hI hj hjm hρ
      have hlog' : Real.logb 2 ((psDd (psDv d j ρ (I.n, I.W, I.sets, I.wt)) : ℝ) *
          psJ (psDv d j ρ (I.n, I.W, I.sets, I.wt))) ≤ psRho (psDv d j ρ (I.n, I.W, I.sets, I.wt)) := by
        show Real.logb 2 ((min d I.n : ℕ) * (j : ℝ)) ≤ ρ
        refine le_trans (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) hlog
        · have : 1 ≤ min d I.n * j := Nat.mul_pos (le_min hd hn) (by omega)
          have : (1 : ℝ) ≤ ((min d I.n : ℕ) : ℝ) * j := by exact_mod_cast this
          linarith
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left d I.n) (Nat.cast_nonneg _)
      have hcov := PSCover_spec _ hok hlog'
      have hlen := hcov.2.2
      have hO := hCout I.n (min d I.n) j ρ hn (le_min hd hn) hρ hj
      have hlen' : ((psList (psDv d j ρ (I.n, I.W, I.sets, I.wt))).length : ℝ) ≤
          Cout * (2 : ℝ) ^ ((Cout : ℝ) * (min d I.n : ℕ) * ρ * L) * ((I.n : ℝ) + 2) ^ Cout := by
        have : ((psList (psDv d j ρ (I.n, I.W, I.sets, I.wt))).length : ℝ) ≤
            (((leastPrimeAbove I.n - 1) * leastPrimeAbove I.n *
              psDN (min d I.n) j ρ ^ ρ : ℕ) : ℝ) := by exact_mod_cast hlen.le
        exact le_trans this hO
      have hd'L : (Cout : ℝ) * (min d I.n : ℕ) * ρ * L ≤ c₀ * d * ρ * L := by
        have h1 : ((min d I.n : ℕ) : ℝ) ≤ d := by exact_mod_cast min_le_left d I.n
        have h2 : (Cout : ℝ) * (min d I.n : ℕ) ≤ c₀ * d :=
          mul_le_mul hcO h1 (Nat.cast_nonneg _) (by linarith)
        have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) ρ)
        exact mul_le_mul_of_nonneg_right h3 hL0
      have hE : (2 : ℝ) ^ ((Cout : ℝ) * (min d I.n : ℕ) * ρ * L) ≤
          ⌈(2 : ℝ) ^ (c₀ * d * ρ * L)⌉₊ :=
        le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hd'L) (Nat.le_ceil _)
      have hX : (1 : ℝ) ≤ (encNats (d :: j :: ρ :: I.nats)).length := by
        have : 1 ≤ (encNats (d :: j :: ρ :: I.nats)).length := by
          simp only [encNats, List.flatMap_cons, List.length_append]
          have : 1 ≤ (encNat d).length := by rw [PPTM_encNat_len]; omega
          omega
        exact_mod_cast this
      have hB : ((I.n : ℝ) + 2) ^ Cout ≤
          ((I.n : ℝ) + (encNats (d :: j :: ρ :: I.nats)).length + 1) ^ (e' + Cout) := by
        calc ((I.n : ℝ) + 2) ^ Cout
            ≤ ((I.n : ℝ) + (encNats (d :: j :: ρ :: I.nats)).length + 1) ^ Cout :=
              pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) I.n]) (by omega)
      have hc : (Cout : ℝ) ≤ ((c' + Cout : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left Cout c'
      rw [hout, if_neg hnot]
      calc ((psList (psDv d j ρ (I.n, I.W, I.sets, I.wt))).length : ℝ)
          ≤ Cout * (2 : ℝ) ^ ((Cout : ℝ) * (min d I.n : ℕ) * ρ * L) * ((I.n : ℝ) + 2) ^ Cout := hlen'
        _ ≤ ((c' + Cout : ℕ) : ℝ) * ⌈(2 : ℝ) ^ (c₀ * d * ρ * L)⌉₊ *
            ((I.n : ℝ) + (encNats (d :: j :: ρ :: I.nats)).length + 1) ^ (e' + Cout) := by
          gcongr
    · have hlt : I.sets.length < j := by unfold SPInst.m at hjm; omega
      rw [hout, if_pos hlt]
      simp only [List.length_nil, CharP.cast_eq_zero]
      positivity
  · -- the sizes of the listed sets
    intro s hs
    by_cases hlt : I.sets.length < j
    · rw [hout, if_pos hlt] at hs; simp at hs
    · rw [hout, if_neg hlt] at hs
      have hjm : j ≤ I.m := by unfold SPInst.m; omega
      have hok := PSTop_ok d j ρ I hd hρ hI hj hjm
      have hn : 1 ≤ I.n := PSTop_n_pos I d j ρ hI hj hjm hρ
      have hlog' : Real.logb 2 ((psDd (psDv d j ρ (I.n, I.W, I.sets, I.wt)) : ℝ) *
          psJ (psDv d j ρ (I.n, I.W, I.sets, I.wt))) ≤ psRho (psDv d j ρ (I.n, I.W, I.sets, I.wt)) := by
        show Real.logb 2 ((min d I.n : ℕ) * (j : ℝ)) ≤ ρ
        refine le_trans (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) hlog
        · have : 1 ≤ min d I.n * j := Nat.mul_pos (le_min hd hn) (by omega)
          have : (1 : ℝ) ≤ ((min d I.n : ℕ) : ℝ) * j := by exact_mod_cast this
          linarith
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left d I.n) (Nat.cast_nonneg _)
      obtain ⟨h1, h2, h3⟩ := (PSCover_spec _ hok hlog').1 s hs
      refine ⟨h1, h2, ?_⟩
      have hd' : 1 ≤ min d I.n := le_min hd hn
      have hsz := PSArith_size (min d I.n) j ρ hd' hρ (by omega)
      have h3' : (s.length : ℝ) < ((2 * ρ * psDN (min d I.n) j ρ : ℕ) : ℝ) := by exact_mod_cast h3
      have hr1 : (1 : ℝ) ≤ (j : ℝ) / ρ := by linarith
      have hA : (2 : ℝ) ^ (21 * min d I.n) ≤ (2 : ℝ) ^ (c₀ * d) := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h1 : ((min d I.n : ℕ) : ℝ) ≤ d := by exact_mod_cast min_le_left d I.n
        rw [Nat.cast_mul]
        have h2 : (21 : ℝ) * ((min d I.n : ℕ) : ℝ) ≤ c₀ * d :=
          mul_le_mul (by exact_mod_cast hc21) h1 (Nat.cast_nonneg _) (by linarith)
        exact_mod_cast h2
      have hB : ((j : ℝ) / ρ) ^ (min d I.n) ≤ ((j : ℝ) / ρ) ^ d :=
        pow_le_pow_right₀ hr1 (min_le_left d I.n)
      calc (s.length : ℝ) < _ := h3'
        _ ≤ (2 : ℝ) ^ (21 * min d I.n) * ρ * ((j : ℝ) / ρ) ^ (min d I.n) := hsz
        _ ≤ (2 : ℝ) ^ (c₀ * d) * ρ * ((j : ℝ) / ρ) ^ d := by gcongr
  · -- coverage
    intro hF
    by_cases hlt : I.sets.length < j
    · exfalso
      obtain ⟨F, hF1, hF2⟩ := hF
      exact PSTM_nopack I j (by unfold SPInst.m; omega) F hF1 hF2
    · rw [hout, if_neg hlt]
      have hjm : j ≤ I.m := by unfold SPInst.m; omega
      have hok := PSTop_ok d j ρ I hd hρ hI hj hjm
      have hn : 1 ≤ I.n := PSTop_n_pos I d j ρ hI hj hjm hρ
      have hlog' : Real.logb 2 ((psDd (psDv d j ρ (I.n, I.W, I.sets, I.wt)) : ℝ) *
          psJ (psDv d j ρ (I.n, I.W, I.sets, I.wt))) ≤ psRho (psDv d j ρ (I.n, I.W, I.sets, I.wt)) := by
        show Real.logb 2 ((min d I.n : ℕ) * (j : ℝ)) ≤ ρ
        refine le_trans (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) hlog
        · have : 1 ≤ min d I.n * j := Nat.mul_pos (le_min hd hn) (by omega)
          have : (1 : ℝ) ≤ ((min d I.n : ℕ) : ℝ) * j := by exact_mod_cast this
          linarith
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left d I.n) (Nat.cast_nonneg _)
      exact (PSCover_spec _ hok hlog').2.1 hF
  · -- the machine
    intro i
    obtain ⟨T, S, hrun, hT, hS⟩ := hC0 d j ρ i I hd hρ hI hlog hj
    have hrun' : psTopM.Runs (encNats (d :: j :: ρ :: i :: I.nats)) T S (optListWord out[i]?) := by
      have h1 : psCoreM.Runs (psPre (encNats (d :: j :: ρ :: i :: I.nats))) T S out[i]? := by
        rw [PSDecode_eq]; exact hrun
      have h2 : (Stepped.mapIn psPre psCoreM).Runs (encNats (d :: j :: ρ :: i :: I.nats)) T S
          out[i]? := Stepped.mapIn_runs h1
      exact Stepped.mapOut_runs (f := optListWord) h2
    set X := (encNats (d :: j :: ρ :: i :: I.nats)).length with hX
    have hbase := PSTM_len d j ρ i I
    rw [← hX] at hbase
    have hbase1 : I.n + size ((I.n, I.W, I.sets, I.wt) : PI) + size i + 2 ≤ 6 * (I.n + X + 1) := by
      omega
    -- space
    have hSb : S ≤ (C0 * 6 ^ C0 + C0) * (I.n + X + 1) ^ C0 := by
      have h6 := Nat.pow_le_pow_left hbase C0
      rw [mul_pow] at h6
      calc S ≤ C0 * (6 ^ C0 * (I.n + X + 1) ^ C0) := le_trans hS (Nat.mul_le_mul_left _ h6)
        _ = C0 * 6 ^ C0 * (I.n + X + 1) ^ C0 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    -- time
    have hr0 : (0 : ℝ) ≤ (C0 : ℝ) * d * ρ * L := by positivity
    have hTb : T ≤ (C0 * 6 ^ C0 + C0) * ⌈(2 : ℝ) ^ (1 * ((C0 : ℝ) * d * ρ * L))⌉₊ *
        (I.n + X + 1) ^ C0 := by
      rw [one_mul]
      have h6 : ((I.n : ℝ) + size ((I.n, I.W, I.sets, I.wt) : PI) + size i + 2) ^ C0 ≤
          (6 : ℝ) ^ C0 * ((I.n + X + 1 : ℕ) : ℝ) ^ C0 := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast hbase1
      have h1 : (T : ℝ) ≤ C0 * ⌈(2 : ℝ) ^ ((C0 : ℝ) * d * ρ * L)⌉₊ *
          ((6 : ℝ) ^ C0 * ((I.n + X + 1 : ℕ) : ℝ) ^ C0) := by
        refine le_trans hT ?_
        gcongr
        exact Nat.le_ceil _
      have h2 : (T : ℝ) ≤ (((C0 * 6 ^ C0 + C0) * ⌈(2 : ℝ) ^ ((C0 : ℝ) * d * ρ * L)⌉₊ *
          (I.n + X + 1) ^ C0 : ℕ) : ℝ) := by
        refine le_trans h1 ?_
        push_cast
        have hp : (0 : ℝ) ≤ ⌈(2 : ℝ) ^ ((C0 : ℝ) * d * ρ * L)⌉₊ * ((I.n : ℝ) + X + 1) ^ C0 := by
          positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) C0]
      exact_mod_cast h2
    have hrun'' := hbr (encNats (d :: j :: ρ :: i :: I.nats)) (optListWord out[i]?)
      ((C0 : ℝ) * d * ρ * L) (I.n + X) (I.n + X) T S hr0 (by omega) le_rfl hrun' hTb hSb
    refine RingCSP.Space2.OutputsWithinTimeSpace.mono hrun'' ?_ ?_
    · have hce : ⌈(2 : ℝ) ^ (c₀' * ((C0 : ℝ) * d * ρ * L))⌉₊ ≤ ⌈(2 : ℝ) ^ (c₀ * d * ρ * L)⌉₊ := by
        apply Nat.ceil_mono
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have := mul_le_mul_of_nonneg_right hcB hdρL
        nlinarith
      have hp : (I.n + X + 1) ^ e' ≤ (I.n + X + 1) ^ (e' + Cout) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hce) hp
    · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

end RingCSP.Sparse2
