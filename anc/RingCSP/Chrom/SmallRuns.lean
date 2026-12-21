module

public import RingCSP.Chrom.ChDefs
public import RingCSP.Value.Runs
public import RingCSP.Chrom.ColInst
public import RingCSP.Chrom.ColSize
public import RingCSP.Chrom.ColLam

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem SmallRuns_colWord_eq (g : CG) (q : ℕ) (hn : g.1 ≤ 2 * g.2.length)
    (hq : q ≤ q0 g.2.length) : colWord (g, q) = vInput g.2.length (colInst g q) := by
  unfold colWord
  rw [colArg_eq (g, q) hn hq]

private theorem SmallRuns_bodyLam_eq (c : ℝ) (m q : ℕ) (hq : q ≤ q0 m) :
    bodyLam c m q = ⌈(2 : ℝ) ^ (c * m * (2 * Real.logb 2 q) /
      Real.sqrt (Real.logb 2 (2 + (m : ℝ))))⌉₊ := by
  unfold bodyLam
  simp only [hq, ↓reduceIte]

private theorem SmallRuns_bound (c : ℝ) (hc : 0 < c) (g : CG) (hg : CGOK g)
    (hn : g.1 ≤ 2 * g.2.length) (hm : 1 ≤ g.2.length) (q : ℕ) (hq2 : 2 ≤ q)
    (hq : q ≤ q0 g.2.length) :
    vLam c g.2.length (colInst g q) * ((vInput g.2.length (colInst g q)).length + 1) ≤
      (bodyLam c g.2.length q * (g.2.length + 2)) ^ 14 := by
  have hqm : q ≤ g.2.length + 2 := hq.trans (q0_le _)
  have h1 := colLam_le c hc g hg hn hm q hq2 hqm
  have h2 := colWord_length g hg hn q hqm
  have hV : vLam c g.2.length (colInst g q) ≤ bodyLam c g.2.length q * (g.2.length + 2) ^ 6 := by
    rw [SmallRuns_bodyLam_eq c _ q hq]
    exact h1
  calc vLam c g.2.length (colInst g q) * ((vInput g.2.length (colInst g q)).length + 1)
      ≤ (bodyLam c g.2.length q * (g.2.length + 2) ^ 6) * (g.2.length + 2) ^ 8 :=
        Nat.mul_le_mul hV h2
    _ = bodyLam c g.2.length q * (g.2.length + 2) ^ 14 := by ring
    _ ≤ bodyLam c g.2.length q ^ 14 * (g.2.length + 2) ^ 14 :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
    _ = (bodyLam c g.2.length q * (g.2.length + 2)) ^ 14 := by ring

/-- **H09.** -/
theorem small_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ e : ℕ, ∀ (g : CG) (q : ℕ), CGOK g → g.1 ≤ 2 * g.2.length →
      1 ≤ g.2.length → 2 ≤ q → q ≤ q0 g.2.length →
      ∃ t Sz : ℕ, t ≤ (bodyLam c g.2.length q * (g.2.length + 2)) ^ e ∧
        Sz ≤ (bodyLam c g.2.length q * (g.2.length + 2)) ^ e ∧
        (smallM c1 cp x0).Runs (g, q) t Sz (colAns g q) := by
  obtain ⟨x0, c, hc, e', hv⟩ := vM_runs c1 hc1 cp
  refine ⟨x0, c, hc, 14 * e', ?_⟩
  intro g q hg hn hm hq2 hq
  obtain ⟨t, Sz, ht, hSz, hrun⟩ :=
    hv g.2.length (colInst g q) hm (colInst_wf g hg q (by omega))
  have hX := SmallRuns_bound c hc g hg hn hm q hq2 hq
  refine ⟨t, Sz, ?_, ?_, ?_⟩
  · exact (ht.trans (Nat.pow_le_pow_left hX e')).trans (le_of_eq (pow_mul _ _ _).symm)
  · exact (hSz.trans (Nat.pow_le_pow_left hX e')).trans (le_of_eq (pow_mul _ _ _).symm)
  · have hA : vAns g.2.length (colInst g q) = colAns g q :=
      Bool.eq_iff_iff.2 ((vAns_eq_true _ _).trans ((colInst_hasCost g hg q (by omega)).trans
        (colAns_eq_true g q).symm))
    have hinner : (Stepped.mapIn colWord (vM c1 cp x0)).Runs (g, q) t Sz
        [vAns g.2.length (colInst g q)] := by
      apply Stepped.mapIn_runs
      rw [SmallRuns_colWord_eq g q hn hq]
      exact hrun
    have hout := Stepped.mapOut_runs (f := fun w : List Bool => w.headD false) hinner
    have heq : (fun w : List Bool => w.headD false) [vAns g.2.length (colInst g q)] =
        colAns g q := by
      simp [hA]
    unfold smallM
    rw [← heq]
    exact hout

end RingCSP.Chrom
