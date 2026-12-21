module

public import RingCSP.UnifSeg.SegBits
public import RingCSP.UnifSeg.SegLabels
public import RingCSP.Rcsp.SqrtPhi

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

variable (st : STab) {c₀ : ℕ}

private lemma SegWidth_listsum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

private lemma SegWidth_crcc (θ : ℕ) :
    st.crC θ + st.ccC θ = ∑ t ∈ Finset.range st.ns,
      (gCr (st.tabAt t) (st.dig θ t) + gCc (st.tabAt t) (st.dig θ t)) := by
  unfold STab.crC STab.ccC STab.offC
  rw [SegWidth_listsum, SegWidth_listsum, ← Finset.sum_add_distrib]

private lemma SegWidth_term (hlam : 1 ≤ st.lam) (hmu1 : 1 ≤ st.mu) (hml : st.mu ≤ st.lam)
    (hM : RankP c₀ st.mu st.tM.N st.tM.crf st.tM.ccf)
    (hL : RankP c₀ (st.w (st.ns - 1)) st.tL.N st.tL.crf st.tL.ccf) (θ t : ℕ) (ht : t < st.ns) :
    ((gCr (st.tabAt t) (st.dig θ t) + gCc (st.tabAt t) (st.dig θ t) : ℕ) : ℝ) ≤
      2 * Real.sqrt 2 * (st.w t : ℝ) + c₀ * Real.logb 2 (2 * (st.w t : ℝ)) := by
  have hw : 1 ≤ st.w t := segW_pos hlam hmu1 hml ht
  have hw' : (1 : ℝ) ≤ st.w t := by exact_mod_cast hw
  have hnn : 0 ≤ 2 * Real.sqrt 2 * (st.w t : ℝ) + c₀ * Real.logb 2 (2 * (st.w t : ℝ)) := by
    have : 0 ≤ Real.logb 2 (2 * (st.w t : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
    positivity
  unfold STab.tabAt
  split_ifs with h1
  · have hwt : st.w t = st.mu := segW_of_lt h1
    unfold gCr gCc
    split_ifs with h2
    · rw [hwt]; exact hM _ h2
    · simpa using hnn
  · have hte : t = st.ns - 1 := by omega
    unfold gCr gCc
    split_ifs with h2
    · have := hL _ h2; rw [← hte] at this; exact this
    · simpa using hnn

/-- **G04.** -/
theorem segC_le {l0 : ℕ} (hl0 : 1 ≤ l0) (hlam : 1 ≤ st.lam) (hmu : st.mu = segLen st.lam l0)
    (hM : RankP c₀ st.mu st.tM.N st.tM.crf st.tM.ccf)
    (hL : RankP c₀ (st.w (st.ns - 1)) st.tL.N st.tL.crf st.tL.ccf) (θ : ℕ) :
    ((st.crC θ + st.ccC θ : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * st.lam + ExW c₀ st.lam l0 := by
  have hmu1 : 1 ≤ st.mu := hmu ▸ segLen_pos _ _
  have hml : st.mu ≤ st.lam := hmu ▸ segLen_le l0 hlam
  rw [SegWidth_crcc, Nat.cast_sum]
  refine (Finset.sum_le_sum fun t ht =>
    SegWidth_term st hlam hmu1 hml hM hL θ t (Finset.mem_range.mp ht)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum : ∑ t ∈ Finset.range st.ns, (st.w t : ℝ) = st.lam := by
    have := sum_segW hmu1 hml
    exact_mod_cast this
  rw [hsum]
  gcongr
  have hl0r : (1 : ℝ) ≤ l0 := by exact_mod_cast hl0
  have hlamr : (1 : ℝ) ≤ st.lam := by exact_mod_cast hlam
  have hA : 0 ≤ (c₀ : ℝ) * Real.logb 2 (2 * (st.lam : ℝ)) := by
    have : 0 ≤ Real.logb 2 (2 * (st.lam : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
    positivity
  have hB : 0 ≤ 2 * (st.lam : ℝ) * c₀ * Real.logb 2 (2 * (l0 : ℝ)) / l0 := by
    have : 0 ≤ Real.logb 2 (2 * (l0 : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
    positivity
  unfold ExW
  rcases le_or_gt st.lam l0 with h | h
  · have hs : st.ns = 1 := by unfold STab.ns; rw [hmu]; exact nSeg_segLen_eq_one h
    have hw0 : st.w 0 = st.lam := by
      have := sum_segW hmu1 hml
      rw [show nSeg st.lam st.mu = 1 from hs] at this
      simpa [STab.w] using this
    rw [hs, Finset.sum_range_one, hw0]
    linarith
  · have hmul0 : st.mu = l0 := by rw [hmu]; unfold segLen; omega
    have hterm : ∀ t ∈ Finset.range st.ns, Real.logb 2 (2 * (st.w t : ℝ)) ≤
        Real.logb 2 (2 * (l0 : ℝ)) := by
      intro t ht
      have hw : 1 ≤ st.w t := segW_pos hlam hmu1 hml (Finset.mem_range.mp ht)
      have hwl : st.w t ≤ l0 := hmul0 ▸ segW_le hmu1 hml t
      have hw' : (1 : ℝ) ≤ st.w t := by exact_mod_cast hw
      have hwl' : (st.w t : ℝ) ≤ l0 := by exact_mod_cast hwl
      exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hs : (st.ns : ℝ) * l0 ≤ 2 * st.lam := by
      have := nSeg_segLen_le (lam := st.lam) hl0 h.le
      rw [← hmu] at this; exact this
    have hlog : 0 ≤ Real.logb 2 (2 * (l0 : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
    have hc : (0 : ℝ) ≤ c₀ := by positivity
    have key : (c₀ : ℝ) * ∑ t ∈ Finset.range st.ns, Real.logb 2 (2 * (st.w t : ℝ)) ≤
        2 * (st.lam : ℝ) * c₀ * Real.logb 2 (2 * (l0 : ℝ)) / l0 := by
      rw [le_div_iff₀ (by linarith)]
      calc (c₀ : ℝ) * (∑ t ∈ Finset.range st.ns, Real.logb 2 (2 * (st.w t : ℝ))) * l0
          ≤ c₀ * (st.ns * Real.logb 2 (2 * (l0 : ℝ))) * l0 := by gcongr
        _ = c₀ * Real.logb 2 (2 * (l0 : ℝ)) * (st.ns * l0) := by ring
        _ ≤ c₀ * Real.logb 2 (2 * (l0 : ℝ)) * (2 * st.lam) := by gcongr
        _ = 2 * (st.lam : ℝ) * c₀ * Real.logb 2 (2 * (l0 : ℝ)) := by ring
    linarith

end RingCSP.UnifSeg
