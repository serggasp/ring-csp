module

public import RingCSP.UnifSeg.STabP
public import RingCSP.UnifSeg.SegBits
public import RingCSP.UnifSeg.SNodeDefs

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

/-- The segment tables unfold to the plain pieces tables (both guards hold). -/
private theorem stabOf_eq_SStab (c1 cp : ℕ) (pad : List Unit) (lam l0 : ℕ) (hlam : 1 ≤ lam)
    (hl0 : 1 ≤ l0) (hpad : 2 ^ (cp * l0) ≤ pad.length) :
    stabOf c1 cp pad lam l0 = ⟨lam, segLen lam l0, piecesTab c1 (segLen lam l0),
      piecesTab c1 (lam - (nSeg lam (segLen lam l0) - 1) * segLen lam l0)⟩ := by
  have hm1 : 1 ≤ segLen lam l0 := segLen_pos lam l0
  have hml0 : segLen lam l0 ≤ l0 := segLen_le_l0 lam hl0
  have hmlam : segLen lam l0 ≤ lam := by unfold segLen; omega
  have h1 := segW_last hm1 hmlam
  have h2 := segW_le hm1 hmlam (nSeg lam (segLen lam l0) - 1)
  rw [h1] at h2
  have hgM : 2 ^ (cp * segLen lam l0) ≤ pad.length :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left cp hml0)) hpad
  have hgL : 2 ^ (cp * (lam - (nSeg lam (segLen lam l0) - 1) * segLen lam l0)) ≤ pad.length :=
    le_trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left cp (h2.trans hml0))) hpad
  unfold stabOf tabG
  rw [if_pos hgM, if_pos hgL]

/-- **G06.** The tables of an amplified `znf` node are right when the pad is long enough. -/
theorem stabOf_props (c1 : ℕ) (hc1 : C1OK c1) : ∃ c₀ DP : ℕ, ∀ (cp : ℕ) (pad : List Unit)
    (lam l0 : ℕ), 1 ≤ lam → 1 ≤ l0 → 2 ^ (cp * l0) ≤ pad.length →
    (stabOf c1 cp pad lam l0).lam = lam ∧ (stabOf c1 cp pad lam l0).mu = segLen lam l0 ∧
    (let st := stabOf c1 cp pad lam l0
     PiecesProps c₀ DP st.mu st.tM.N st.tM.Af st.tM.crf st.tM.ccf st.tM.frf st.tM.hrf
        st.tM.fcf st.tM.hcf ∧
      PiecesProps c₀ DP (st.w (st.ns - 1)) st.tL.N st.tL.Af st.tL.crf st.tL.ccf st.tL.frf
        st.tL.hrf st.tL.fcf st.tL.hcf ∧
      RankP c₀ st.mu st.tM.N st.tM.crf st.tM.ccf ∧
      RankP c₀ (st.w (st.ns - 1)) st.tL.N st.tL.crf st.tL.ccf) := by
  obtain ⟨c₀, DP, hT⟩ := tab_propsP c1 hc1
  refine ⟨c₀, DP, fun cp pad lam l0 hlam hl0 hpad => ?_⟩
  rw [stabOf_eq_SStab c1 cp pad lam l0 hlam hl0 hpad]
  have hm1 : 1 ≤ segLen lam l0 := segLen_pos lam l0
  have hmlam : segLen lam l0 ≤ lam := by unfold segLen; omega
  have hml0 : segLen lam l0 ≤ l0 := segLen_le_l0 lam hl0
  have hwl1 : 1 ≤ lam - (nSeg lam (segLen lam l0) - 1) * segLen lam l0 := by
    have := segW_pos (t := nSeg lam (segLen lam l0) - 1) hlam hm1 hmlam (by have := nSeg_pos lam (segLen lam l0); omega)
    rwa [segW_last hm1 hmlam] at this
  have hw : (⟨lam, segLen lam l0, piecesTab c1 (segLen lam l0),
      piecesTab c1 (lam - (nSeg lam (segLen lam l0) - 1) * segLen lam l0)⟩ : STab).w
        ((⟨lam, segLen lam l0, piecesTab c1 (segLen lam l0),
      piecesTab c1 (lam - (nSeg lam (segLen lam l0) - 1) * segLen lam l0)⟩ : STab).ns - 1)
      = lam - (nSeg lam (segLen lam l0) - 1) * segLen lam l0 := by
    show segW lam (segLen lam l0) (nSeg lam (segLen lam l0) - 1) = _
    exact segW_last hm1 hmlam
  obtain ⟨-, hPM, hRM⟩ := hT (segLen lam l0) hm1
  obtain ⟨-, hPL, hRL⟩ := hT _ hwl1
  refine ⟨rfl, rfl, ?_⟩
  dsimp only
  rw [hw]
  exact ⟨hPM, hPL, hRM, hRL⟩

end RingCSP.UnifSeg
