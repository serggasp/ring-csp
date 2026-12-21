module

public import RingCSP.UnifSeg.SNodeDefs
public import RingCSP.Unif.UPDefs

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSP.Rcsp RingCSP.Alg RingCSP.Unif Groundwork

/-- The representation type of segment tables. -/
abbrev STabRep : Type := List Unit × List Unit × PTabRep × PTabRep

/-- The representation of segment tables (`λ`, `μ` unary). -/
def STab.rep (st : STab) : STabRep := (unaryU st.lam, unaryU st.mu, st.tM.rep, st.tL.rep)

/-- The representation type of a frame. -/
abbrev SFrameRep : Type :=
  (SDataRep × List Unit × List ℕ) ⊕ (List (List ℕ) × ℕ × STabRep × List Unit × List ℕ)

/-- The representation of a frame (`K` unary). -/
def SFrame.rep : SFrame → SFrameRep
  | .gen sd K pi => .inl (sd.rep, unaryU K, pi)
  | .amp T s st K pi => .inr (T, s, st.rep, unaryU K, pi)

/-- The representation type of a level list (all entries unary). -/
abbrev KsSRep : Type := List (List Unit × List Unit × List Unit)

/-- The representation of a level list. -/
def ksSRep (ks : List SLevel) : KsSRep :=
  ks.map fun p => (unaryU p.1, unaryU p.2.1, unaryU p.2.2)

/-- The representation type of a node: a nested sum over the 14 constructors. -/
abbrev SNodeRep : Type :=
  ℤ ⊕ (ℕ × List ℕ) ⊕ SDataRep ⊕ (SDataRep × ℕ) ⊕ (KsSRep × List Unit × SDataRep) ⊕
    (KsSRep × List Unit × List SFrameRep) ⊕ (KsSRep × List Unit × STabRep × List SFrameRep) ⊕
    (KsSRep × List Unit × STabRep × ℕ × List SFrameRep) ⊕ (ℕ × List SFrameRep) ⊕
    (SFrameRep × List SFrameRep × ℕ × List ℕ) ⊕ (SFrameRep × List SFrameRep × ℕ × List ℕ × ℕ) ⊕
    (SFrameRep × List SFrameRep × ℕ × List ℕ) ⊕ (SFrameRep × List SFrameRep × ℕ × List ℕ × ℕ) ⊕
    (SDataRep × ℕ × List ℕ)

/-- The representation of a node. -/
def SNode.rep : SNode → SNodeRep
  | .cst v => .inl v
  | .ev q => .inr (.inl q)
  | .bfAll sd => .inr (.inr (.inl sd.rep))
  | .bfAsg sd φ => .inr (.inr (.inr (.inl (sd.rep, φ))))
  | .root ks pad sd => .inr (.inr (.inr (.inr (.inl (ksSRep ks, pad, sd.rep)))))
  | .znf ks pad ctx =>
    .inr (.inr (.inr (.inr (.inr (.inl (ksSRep ks, pad, ctx.map SFrame.rep))))))
  | .ampSum ks pad st ctx =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inl (ksSRep ks, pad, st.rep, ctx.map SFrame.rep)))))))
  | .sigma ks pad st s ctx =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ksSRep ks, pad, st.rep, s,
      ctx.map SFrame.rep))))))))
  | .bfProd y ctx =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (y, ctx.map SFrame.rep)))))))))
  | .classSum fr ctx A z =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr.rep, ctx.map SFrame.rep, A,
      z))))))))))
  | .classProd fr ctx A z y =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr.rep,
      ctx.map SFrame.rep, A, z, y)))))))))))
  | .lineSum fr ctx a w =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr.rep,
      ctx.map SFrame.rep, a, w))))))))))))
  | .lineProd fr ctx a w y =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr.rep,
      ctx.map SFrame.rep, a, w, y)))))))))))))
  | .rtSumS sd c w =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (sd.rep, c,
      w)))))))))))))

instance : HasSize STab := ⟨fun t => size t.rep⟩
instance : Enc STab := ⟨fun t => Enc.toV t.rep⟩
instance : HasSize SFrame := ⟨fun fr => size fr.rep⟩
instance : Enc SFrame := ⟨fun fr => Enc.toV fr.rep⟩
set_option synthInstance.maxSize 4000 in
instance : HasSize SNode := ⟨fun n => size n.rep⟩
set_option synthInstance.maxSize 4000 in
instance : Enc SNode := ⟨fun n => Enc.toV n.rep⟩

instance instCarriedSTab : Carried STab := ⟨fun t => by exact Carried.le t.rep⟩
set_option synthInstance.maxSize 2000 in
instance instCarriedSFrame : Carried SFrame := ⟨fun fr => by exact Carried.le fr.rep⟩
set_option synthInstance.maxSize 4000 in
instance instCarriedSNode : Carried SNode := ⟨fun n => by exact Carried.le n.rep⟩

/-- The frames carried by a node (for the size invariants of the units `P09`, `P10`). -/
def SNode.ctxOf : SNode → SCtx
  | .znf _ _ ctx => ctx
  | .ampSum _ _ _ ctx => ctx
  | .sigma _ _ _ _ ctx => ctx
  | .bfProd _ ctx => ctx
  | .classSum fr ctx _ _ => fr :: ctx
  | .classProd fr ctx _ _ _ => fr :: ctx
  | .lineSum fr ctx _ _ => fr :: ctx
  | .lineProd fr ctx _ _ _ => fr :: ctx
  | _ => []

end RingCSP.UnifSeg
