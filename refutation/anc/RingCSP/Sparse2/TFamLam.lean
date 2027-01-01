module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.WFree.PtSel
public import RingCSP.Cont.PMRate

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

/-- Copy of the private `Q_eng_le` of `RingCSP/Cont/PMRate.lean`. -/
private theorem TFamLam_eng_le (c : ℝ) (hc : 0 < c) (d : ℕ) (t : SCT)
    (hlen : ∀ A ∈ t.2.2.1, A.length ≤ d) (j : ℕ) (pad : List Unit) (F : List ℕ) (M : ℝ)
    (hM : 9 ≤ M) (hnv : ((d + 1) * F.length : ℕ) ≤ M) :
    (engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j pad F) : ℝ) ≤
      (2 : ℝ) ^ (c * Real.sqrt 2 * 3 * M / Real.sqrt (1 / 2 * Real.logb 2 M)) + 1 := by
  set C := pkCspL t.2.2.1 t.2.2.2 (bigBL t.2.2.2 F) F with hC
  set deg := pad.take ((j + 1) * bigBL t.2.2.2 F) with hdeg
  have hb : famBCsp t.2.2.1 t.2.2.2 j pad F = toBCspU C deg := rfl
  have hWF := R_famB_WF t j pad F
  rw [hb] at hWF ⊢
  have hnv' : C.nv ≤ (d + 1) * F.length := by
    rw [hC, R_pkCspL_eq]
    apply pkCsp_nv_le
    intro i _
    refine (List.toFinset_card_le _).trans ?_
    rcases getD_mem_or t.2.2.1 i with h | h
    · exact hlen _ h
    · rw [h]; simp
  have hm : (toBCspU C deg).m = C.nv := by
    simp only [BCsp.m, BCsp.sc, toBCspU, List.length_map]
    rw [hC, R_pkCspL_len]
  have hsc3 : ∀ k, ((toBCspU C deg).scope k).length ≤ 3 := by
    intro k
    simp only [BCsp.scope, BCsp.sc, toBCspU]
    rcases getD_mem_or (C.cons.map Prod.fst) k with h | h
    · obtain ⟨c', hc', he⟩ := List.mem_map.1 h
      rw [← he]
      have := pkCsp_scopes _ _ _ _ c' (by rw [hC, R_pkCspL_eq] at hc'; exact hc')
      exact this.1
    · rw [h]; simp
  have hcw : ∀ k, bCw (toBCspU C deg) k ≤ 3 := by
    intro k
    have := bCw_le (toBCspU C deg) k 1 (by
      intro x _
      simp only [BCsp.domAt, BCsp.dom, toBCspU, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> simp)
    have h3 : (((toBCspU C deg).scope k).length : ℝ) ≤ 3 := by exact_mod_cast hsc3 k
    push_cast at this
    linarith
  have hnvR : (C.nv : ℝ) ≤ M := le_trans (by exact_mod_cast hnv') hnv
  apply engLam_le c 3 (1 / 2) M hc (by norm_num) (by norm_num) (by norm_num) (by linarith) tabEv _ hWF
  · unfold bTw
    have := List.sum_le_length_nsmul ((List.range (toBCspU C deg).m).map (bCw (toBCspU C deg))) 3 (by
      intro x hx; obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; exact hcw k)
    rw [List.length_map, List.length_range, nsmul_eq_mul, hm] at this
    rw [hm]
    linarith
  · intro k _
    refine (hcw k).trans ?_
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith

/-- The selector does not read the degree pad. -/
private theorem TFamLam_sel (c : ℝ) (I : PI) (j : ℕ) (F : List ℕ) (pad : List Unit) (e : ℕ) :
    ptLam c tabEv (tpFamB I j F) e = ptLam c tabEv (famBCsp (piSets I) (piWt I) j pad F) e := rfl

theorem TFamLam_le (c : ℝ) (hc : 0 < c) (d : ℕ) (I : PI) (hlen : ∀ A ∈ piSets I, A.length ≤ d)
    (j : ℕ) (F : List ℕ) (M : ℝ) (hM : 9 ≤ M) (hnv : (((d + 1) * F.length : ℕ) : ℝ) ≤ M)
    (e : ℕ) (he : e ≤ (j + 1) * bigBL (piWt I) F) :
    (ptLam c tabEv (tpFamB I j F) e : ℝ) ≤
      (2 : ℝ) ^ (c * Real.sqrt 2 * 3 * M / Real.sqrt (1 / 2 * Real.logb 2 M)) + 1 := by
  set pad : List Unit := List.replicate ((j + 1) * bigBL (piWt I) F) () with hpad
  rw [TFamLam_sel c I j F pad e]
  set t : SCT := (0, 0, piSets I, piWt I) with ht
  have hWF := R_famB_WF t j pad F
  have hD : e ≤ (famBCsp (piSets I) (piWt I) j pad F).D := by
    simp [famBCsp, toBCspU, BCsp.D, BCsp.deg, hpad]
    omega
  have h1 := ptLam_le c tabEv _ hWF e hD
  have h2 := TFamLam_eng_le c hc d t hlen j pad F M hM hnv
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (c * Real.sqrt 2 * 3 * M / Real.sqrt (1 / 2 * Real.logb 2 M)) :=
    by positivity
  calc (ptLam c tabEv (famBCsp (piSets I) (piWt I) j pad F) e : ℝ)
      ≤ ((max 1 (engLam c tabEv (famBCsp (piSets I) (piWt I) j pad F)) : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ _ := by
        rw [Nat.cast_max, Nat.cast_one]
        exact max_le (by linarith) h2

end RingCSP.Sparse2
