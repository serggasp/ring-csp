module

public import RingCSP.UnifSeg.SNLocBasic
public import RingCSP.UnifSeg.SNLocLevel
public import RingCSP.UnifSeg.SNLocZnf
public import RingCSP.UnifSeg.SNReach
public import RingCSP.Unif.UNTop
public import RingCSP.Unif.USem

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif RingCSPSpecUniform

variable {R : Type} [CommRing R]

private theorem SNCorrect_Khat_pos (x0 : ℕ) : ∀ j, 0 < Khat x0 j
  | 0 => by
    show 0 < 2 ^ x0
    exact pow_pos (by norm_num) x0
  | j + 1 => by
    show 0 < (2 ^ (3 * j + x0) * Khat x0 j) ^ 2
    exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (SNCorrect_Khat_pos x0 j)) 2

private theorem SNCorrect_ksS_head (x0 j : ℕ) :
    ksS x0 j = (Khat x0 j, ghat x0 j, lam0 x0 j) ::
      (List.range j).reverse.map fun i => (Khat x0 i, ghat x0 i, lam0 x0 i) := by
  simp [ksS, List.range_succ, List.reverse_append]

private theorem SNCorrect_root_ok (x0 j : ℕ) : rootOKS (ksS x0 j) = true := by
  rw [SNCorrect_ksS_head]
  exact decide_eq_true (SNCorrect_Khat_pos x0 j)

/-- **N07.** -/
theorem mean_bfAllS (S : Shape) (f : Fns S R) :
    SNode.mean (envS S f) (.bfAll (sdata S)) = partitionFn S R f :=
  mean_bfAll S f

theorem mean_topS (x0 cp : ℕ) (S : Shape) (hS : S.Reduced) (f : Fns S R) :
    SNode.mean (envS S f) (topS x0 cp (sdata S)) = partitionFn S R f := by
  cases hj : jSel x0 (sdata S) with
  | none =>
    simp only [topS, hj]
    exact mean_bfAllS S f
  | some j =>
    simp only [topS, hj, SNode.mean, SNCorrect_root_ok x0 j, ite_true]
    exact CG_rtS_Z S hS f

/-- The local recurrence at every node reachable from the root (the amplified `znf` case uses
the pad invariant `reach_pad`). -/
private theorem SNCorrect_localRec (env : UO → R) (c1 cp x0 : ℕ) (hc1 : C1OK c1) (sd : SData) :
    ∀ n, (uTreeS c1 cp).Reach (topS x0 cp sd) n →
      (uTreeS c1 cp).LocalRec env (SNode.mean env) n := by
  intro n hn
  cases n with
  | cst v => exact localRecS_cst env c1 cp v
  | ev q => exact localRecS_ev env c1 cp q
  | bfAll sd' => exact localRecS_bfAll env c1 cp sd'
  | bfAsg sd' φ => exact localRecS_bfAsg env c1 cp sd' φ
  | root ks pad sd' => exact localRecS_root env c1 cp ks pad sd'
  | znf ks pad ctx =>
    cases ctx with
    | nil => exact localRecS_znf_bf env c1 cp ks pad [] (by intro fr ctx' h; cases h)
    | cons fr ctx' =>
      by_cases hk : ampOKS ks fr = true
      · have hne : ks ≠ [] := by
          rintro rfl
          simp [ampOKS] at hk
        obtain ⟨hl0, hpad⟩ := reach_pad c1 cp x0 sd _ hn ks pad (fr :: ctx') rfl hne
        exact localRecS_znf_amp env c1 cp hc1 ks pad fr ctx' hk hl0 hpad
      · refine localRecS_znf_bf env c1 cp ks pad (fr :: ctx') ?_
        intro fr' ctx'' h
        simp only [List.cons.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simpa using hk
  | ampSum ks pad st ctx => exact localRecS_ampSum env c1 cp ks pad st ctx
  | sigma ks pad st s ctx => exact localRecS_sigma env c1 cp ks pad st s ctx
  | bfProd y ctx => exact localRecS_bfProd env c1 cp y ctx
  | classSum fr ctx A z => exact localRecS_classSum env c1 cp fr ctx A z
  | classProd fr ctx A z y => exact localRecS_classProd env c1 cp fr ctx A z y
  | lineSum fr ctx a w => exact localRecS_lineSum env c1 cp fr ctx a w
  | lineProd fr ctx a w y => exact localRecS_lineProd env c1 cp fr ctx a w y
  | rtSumS sd' c w => exact localRecS_rtSumS env c1 cp sd' c w

/-- The tree's value (fuel: the height of the root) is the partition function. -/
theorem valS_top (c1 cp x0 : ℕ) (hc1 : C1OK c1) (S : Shape) (hS : S.Reduced) (f : Fns S R) :
    (uTreeS c1 cp).valU (envS S f) ((uTreeS c1 cp).height (topS x0 cp (sdata S)))
      (topS x0 cp (sdata S)) = partitionFn S R f := by
  have hval := UTree.valU_eq_mean (uTreeS c1 cp) (envS S f) (SNode.mean (envS S f))
    (topS x0 cp (sdata S))
    (fun n hn => SNCorrect_localRec (envS S f) c1 cp x0 hc1 (sdata S) n hn)
    (fun n _ => uTreeS_heightOK c1 cp n) (topS x0 cp (sdata S)) .refl
    ((uTreeS c1 cp).height (topS x0 cp (sdata S))) le_rfl
  rw [hval, mean_topS x0 cp S hS f]

end RingCSP.UnifSeg
