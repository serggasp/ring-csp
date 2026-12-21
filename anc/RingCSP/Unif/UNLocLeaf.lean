module

public import RingCSP.Unif.UNodeMean

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

variable {R : Type} [CommRing R] (env : UO → R) (c1 : ℕ)

theorem localRec_cst (v : ℤ) : (uTree c1).LocalRec env (UNode.mean env) (.cst v) := by
  simp only [UTree.LocalRec, uTree, UNode.kind, UNode.cval, UNode.mean]

theorem localRec_ev (q : UO) : (uTree c1).LocalRec env (UNode.mean env) (.ev q) := by
  simp only [UTree.LocalRec, uTree, UNode.kind, UNode.evq, UNode.mean]

theorem localRec_bfAll (sd : SData) : (uTree c1).LocalRec env (UNode.mean env) (.bfAll sd) := by
  simp only [UTree.LocalRec, uTree, UNode.kind, UNode.arity, UNode.child, UNode.mean]

theorem localRec_bfAsg (sd : SData) (φ : ℕ) :
    (uTree c1).LocalRec env (UNode.mean env) (.bfAsg sd φ) := by
  simp only [UTree.LocalRec, uTree, UNode.kind, UNode.arity, UNode.child, UNode.mean]

theorem localRec_rtSumS (sd : SData) (c : ℕ) (w : List ℕ) :
    (uTree c1).LocalRec env (UNode.mean env) (.rtSumS sd c w) := by
  simp only [UTree.LocalRec, uTree, UNode.kind, UNode.arity, UNode.child, UNode.mean, CG_rtS]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

end RingCSP.Unif
