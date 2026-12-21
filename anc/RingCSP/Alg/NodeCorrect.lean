module

public import RingCSP.Alg.NodeLocalLevel
public import RingCSP.Alg.NodeHeight
public import RingCSP.Front.CNFShape

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front

variable {R : Type} [CommRing R]

theorem localRec_all (n : Node) : rcspTree.LocalRec (Node.mean (R := R)) n := by
  cases n with
  | leaf v => exact localRec_leaf v
  | root ks G => exact localRec_root ks G
  | znf ks ctx => exact localRec_znf ks ctx
  | sigma ks s ctx => exact localRec_sigma ks s ctx
  | bfProd y ctx => exact localRec_bfProd y ctx
  | classSum fr ctx A z => exact localRec_classSum fr ctx A z
  | classProd fr ctx A z y => exact localRec_classProd fr ctx A z y
  | lineSum fr ctx a w => exact localRec_lineSum fr ctx a w
  | lineProd fr ctx a w y => exact localRec_lineProd fr ctx a w y
  | rtSum G c w => exact localRec_rtSum G c w

theorem rcsp_correct (n : ℕ) (G : RCNF) (hwf : G.WF n) (hcov : G.Covers n) (ks : List ℕ)
    (hks : rootOK ks = true) :
    rcspTree.valF (R := R) (rcspTree.height (Node.root ks G)) (Node.root ks G) = (G.numSat n : R) := by
  have hrec : ∀ m, rcspTree.Reach (Node.root ks G) m →
      rcspTree.LocalRec (Node.mean (R := R)) m := fun m _ => localRec_all m
  have hh : ∀ m, rcspTree.Reach (Node.root ks G) m → rcspTree.HeightOK m :=
    fun m _ => heightOK_all m
  rw [rcspTree.valF_root_eq_mean Node.mean (Node.root ks G) hrec hh]
  simp only [Node.mean, hks]
  exact RCNF.CG_rt_fn_Z n G hwf hcov

theorem rcsp_correct_rootJ (n : ℕ) (G : RCNF) (hwf : G.WF n) (hcov : G.Covers n) (j : ℕ) :
    rcspTree.valF (R := R) (rcspTree.height (rootJ G j)) (rootJ G j) = (G.numSat n : R) := by
  unfold rootJ
  exact rcsp_correct n G hwf hcov (ksOf j) (rootOK_ksOf j)

theorem rcsp_correct_leafRoot (n : ℕ) (G : RCNF) (hwf : G.WF n) (hcov : G.Covers n) :
    rcspTree.valF (R := R) (rcspTree.height (leafRoot G)) (leafRoot G) = (G.numSat n : R) := by
  unfold leafRoot
  exact rcsp_correct_rootJ n G hwf hcov _

theorem rcsp_correct_val (n : ℕ) (G : RCNF) (hwf : G.WF n) (hcov : G.Covers n) :
    (rcspTree.valF (R := ZMod (2 ^ (n + 1))) (rcspTree.height (leafRoot G)) (leafRoot G)).val =
      G.numSat n := by
  rw [rcsp_correct_leafRoot (R := ZMod (2 ^ (n + 1))) n G hwf hcov]
  exact natCast_zmod_val n _ (numSat_le n G)

end RingCSP.Alg
