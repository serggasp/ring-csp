module

public import RingCSP.Group3W.WLocalLevel
public import RingCSP.Alg.NodeCorrect

@[expose] public section

namespace RingCSP.Group3W

open RingCSP.Rcsp RingCSP.Front RingCSP.Alg

variable {R : Type} [CommRing R]

theorem wheightOK_all (n : Node) : wTree.HeightOK n := by
  by_cases hrt : ∃ G c w, n = .rtSum G c w
  · obtain ⟨G, c, w, rfl⟩ := hrt
    have h := heightOK_all (Node.rtSum G c w)
    unfold TreeSpec.HeightOK at h ⊢
    refine ⟨fun hk => ⟨(h.1 hk).1, fun k _ => ?_⟩, h.2⟩
    show Node.height (wChild (.rtSum G c w) k) < Node.height (.rtSum G c w)
    simp [wChild, Node.height]
  · have hne : ∀ G c w, n ≠ .rtSum G c w := fun G c w he => hrt ⟨G, c, w, he⟩
    have h := heightOK_all n
    unfold TreeSpec.HeightOK at h ⊢
    have hc : ∀ k, wTree.child n k = rcspTree.child n k := fun k => wChild_eq n k hne
    simp only [hc]
    exact h

theorem wlocalRec_all (n : Node) : wTree.LocalRec (wmean (R := R)) n := by
  cases n with
  | leaf v => exact wlocalRec_leaf v
  | root ks G => exact wlocalRec_root ks G
  | znf ks ctx => exact wlocalRec_znf ks ctx
  | sigma ks s ctx => exact wlocalRec_sigma ks s ctx
  | bfProd y ctx => exact wlocalRec_bfProd y ctx
  | classSum fr ctx A z => exact wlocalRec_classSum fr ctx A z
  | classProd fr ctx A z y => exact wlocalRec_classProd fr ctx A z y
  | lineSum fr ctx a w => exact wlocalRec_lineSum fr ctx a w
  | lineProd fr ctx a w y => exact wlocalRec_lineProd fr ctx a w y
  | rtSum G c w => exact wlocalRec_rtSum G c w

/-- **The weighted tree computes the weighted value of its leaf instance**, in every
commutative ring. -/
theorem w_correct (H : RCNF) :
    wTree.valF (R := R) (wTree.height (leafRoot H)) (leafRoot H) = ((cgZ H : ℤ) : R) := by
  rw [wTree.valF_root_eq_mean wmean (leafRoot H) (fun m _ => wlocalRec_all m)
    (fun m _ => wheightOK_all m)]
  unfold leafRoot rootJ
  simp only [wmean, rootOK_ksOf, ite_true]
  unfold cgZ CG.Z CG_rt wfnR
  push_cast
  rfl

end RingCSP.Group3W
