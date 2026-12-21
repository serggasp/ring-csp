module

public import RingCSP.Alg.NodeDefs
public import RingCSP.Alg.EvalDefs
public import StepMachines.Prog.Stepped

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front Groundwork

/-- The size of the evaluated tree below `n` (fuel: the explicit height of `n`). -/
def tsz (n : Node) : ℕ := rcspTree.tsize (rcspTree.height n) n

/-- The tree analogue of `Achievable (Kseq j) (eseq j) (kseq j)` (see the header). -/
def TAch (j : ℕ) : Prop :=
  ∀ lam : ℕ, 1 ≤ lam → ∀ (fr : Frame) (ctx : Ctx), fr.K = Kseq j →
    (∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b) →
    (∀ a b, a < fr.K → b < fr.K → fr.d a b ≤ 2 ^ lam) →
    ∀ t : ℕ, (∀ A z, A < fr.K → tsz (Node.oracleNode (fr :: ctx) A z) ≤ t) →
      tsz (Node.znf (ksOf j).tail (fr :: ctx)) ≤
        (t + 2) * ⌊kseq j * (2 : ℝ) ^ (eseq j * (Kseq j : ℝ) ^ 2 * lam)⌋₊

/-- The leaf machine: on `(M, G)` it evaluates the tree of `leafRoot G` modulo `M`. -/
def leafM : Stepped (ℕ × RCNF) ℕ :=
  Stepped.mapIn (fun p : ℕ × RCNF => (p.1, leafRoot p.2)) rcspTree.evalM

end RingCSP.Alg
