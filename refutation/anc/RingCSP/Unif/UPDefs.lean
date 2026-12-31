module

public import RingCSP.Unif.UNodeDefs
public import RingCSP.Unif.UDefs
public import StepMachines.Prog.Stepped
public import ToTuring.PolyT
public import ToTuring.EncLemmas

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Alg RingCSPSpecUniform Groundwork

/-! ### The generic emitter -/

/-- The index of a kind. -/
def UKind.idx : UKind → ℕ
  | .sum => 0
  | .prod => 1
  | .const => 2
  | .eval => 3
  | .choose => 4

/-- A frame: node, child index (scan position), best index, running result. -/
abbrev EmFrame (Node : Type) : Type := Node × ℕ × ℕ × ℕ

/-- The state: stack, numbers written, instruction count, pad, halted. -/
abbrev EmState (Node : Type) : Type := List (EmFrame Node) × List ℕ × ℕ × List Unit × Bool

namespace UTree

variable {Node : Type} (T : UTree Node UO) (need : Node → ℕ) (wr : OInstr UO → List ℕ)

/-- A fresh frame. -/
def frame0 (n : Node) : EmFrame Node := (n, 0, 0, 0)

/-- Deliver the result index `v` to the stack. -/
def deliverU (v : ℕ) : List (EmFrame Node) → List ℕ → ℕ → List Unit → EmState Node
  | [], nums, b, pad => ([], nums, b, pad, true)
  | (n, k, best, r) :: rest, nums, b, pad =>
    match T.kind n with
    | .sum =>
      if k = 0 then ((n, 1, best, v) :: rest, nums, b, pad, false)
      else ((n, k + 1, best, b) :: rest, nums ++ wr (.add r v), b + 1, pad, false)
    | .prod =>
      if k = 0 then ((n, 1, best, v) :: rest, nums, b, pad, false)
      else ((n, k + 1, best, b) :: rest, nums ++ wr (.mul r v), b + 1, pad, false)
    | _ => ((n, k + 1, best, v) :: rest, nums, b, pad, false)

/-- Push the child `c` of the top frame `fr`, or grow the pad if it is too short for `fr`. -/
def pushU (fr : EmFrame Node) (c : ℕ) (rest : List (EmFrame Node)) (nums : List ℕ) (b : ℕ)
    (pad : List Unit) : EmState Node :=
  if need fr.1 ≤ pad.length then (frame0 (T.child fr.1 c) :: fr :: rest, nums, b, pad, false)
  else (fr :: rest, nums, b, () :: pad, false)

/-- One step of the emitter. -/
def emStep : EmState Node → EmState Node
  | (st, nums, b, pad, true) => (st, nums, b, pad, true)
  | ([], nums, b, pad, false) => ([], nums, b, pad, true)
  | ((n, k, best, r) :: rest, nums, b, pad, false) =>
    match T.kind n with
    | .const =>
      T.deliverU wr (b + (emitConst (O := UO) (T.cval n) b).length - 1) rest
        (nums ++ (emitConst (O := UO) (T.cval n) b).flatMap wr)
        (b + (emitConst (O := UO) (T.cval n) b).length) pad
    | .eval => T.deliverU wr b rest (nums ++ wr (.eval (T.ev n))) (b + 1) pad
    | .sum =>
      if k < T.arity n then T.pushU need (n, k, best, r) k rest nums b pad
      else if T.arity n = 0 then T.deliverU wr b rest (nums ++ wr .zero) (b + 1) pad
      else T.deliverU wr r rest nums b pad
    | .prod =>
      if k < T.arity n then T.pushU need (n, k, best, r) k rest nums b pad
      else if T.arity n = 0 then T.deliverU wr b rest (nums ++ wr .one) (b + 1) pad
      else T.deliverU wr r rest nums b pad
    | .choose =>
      if k < T.arity n then
        ((n, k + 1, if T.score n k < T.score n best then k else best, r) :: rest, nums, b, pad,
          false)
      else if k = T.arity n then T.pushU need (n, k, best, r) best rest nums b pad
      else T.deliverU wr r rest nums b pad

/-- The emitter as a step machine: input the root, output the written numbers as bits. -/
def emitM [HasSize Node] : Stepped Node (List Bool) where
  σ := EmState Node
  init n := ([frame0 n], [], 0, [], false)
  step := T.emStep need wr
  out s := if s.2.2.2.2 then some (encNats s.2.1) else none

end UTree

/-! ### Encodings -/

/-- A number in unary. -/
def unaryU (n : ℕ) : List Unit := List.replicate n ()

/-- The representation type of shape data. -/
abbrev SDataRep : Type := ℕ × ℕ × List ℕ × List (List ℕ)

/-- The representation of shape data. -/
def SData.rep (sd : SData) : SDataRep := (sd.n, sd.m, sd.dom, sd.sc)

/-- The representation type of a table. -/
abbrev PTabRep : Type :=
  List Unit × ℕ × List ℕ × List ℕ × List (List ℤ) × List (List ℤ) × List (List ℤ) × List (List ℤ) ×
    List (List ℤ)

/-- The representation of a table (`λ` in unary: `rU` outputs `2^{cU}` with `cU ≤ 2λ`). -/
def PTab.rep (t : PTab) : PTabRep := (unaryU t.lam, t.N, t.cr, t.cc, t.A, t.fr, t.hr, t.fc, t.hc)

/-- The representation type of a frame. -/
abbrev UFrameRep : Type :=
  (SDataRep × List Unit × List ℕ) ⊕ (List (List ℕ) × ℕ × PTabRep × List Unit × List ℕ)

/-- The representation of a frame (`K` in unary). -/
def UFrame.rep : UFrame → UFrameRep
  | .gen sd K pi => .inl (sd.rep, unaryU K, pi)
  | .amp T s tab K pi => .inr (T, s, tab.rep, unaryU K, pi)

/-- The representation type of a level list (both entries unary). -/
abbrev KsRep : Type := List (List Unit × List Unit)

/-- The representation of a level list. -/
def ksRep (ks : List (ℕ × ℕ)) : KsRep := ks.map fun p => (unaryU p.1, unaryU p.2)

/-- The representation type of a node: a nested sum over the 14 constructors. -/
abbrev UNodeRep : Type :=
  ℤ ⊕ (ℕ × List ℕ) ⊕ SDataRep ⊕ (SDataRep × ℕ) ⊕ (KsRep × SDataRep) ⊕
    (KsRep × List UFrameRep) ⊕ (KsRep × PTabRep × List UFrameRep) ⊕
    (KsRep × PTabRep × ℕ × List UFrameRep) ⊕ (ℕ × List UFrameRep) ⊕
    (UFrameRep × List UFrameRep × ℕ × List ℕ) ⊕ (UFrameRep × List UFrameRep × ℕ × List ℕ × ℕ) ⊕
    (UFrameRep × List UFrameRep × ℕ × List ℕ) ⊕ (UFrameRep × List UFrameRep × ℕ × List ℕ × ℕ) ⊕
    (SDataRep × ℕ × List ℕ)

/-- The representation of a node. -/
def UNode.rep : UNode → UNodeRep
  | .cst v => .inl v
  | .ev q => .inr (.inl q)
  | .bfAll sd => .inr (.inr (.inl sd.rep))
  | .bfAsg sd φ => .inr (.inr (.inr (.inl (sd.rep, φ))))
  | .root ks sd => .inr (.inr (.inr (.inr (.inl (ksRep ks, sd.rep)))))
  | .znf ks ctx => .inr (.inr (.inr (.inr (.inr (.inl (ksRep ks, ctx.map UFrame.rep))))))
  | .ampSum ks tab ctx =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inl (ksRep ks, tab.rep, ctx.map UFrame.rep)))))))
  | .sigma ks tab s ctx =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ksRep ks, tab.rep, s,
      ctx.map UFrame.rep))))))))
  | .bfProd y ctx =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (y, ctx.map UFrame.rep)))))))))
  | .classSum fr ctx A z =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr.rep, ctx.map UFrame.rep, A,
      z))))))))))
  | .classProd fr ctx A z y =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr.rep,
      ctx.map UFrame.rep, A, z, y)))))))))))
  | .lineSum fr ctx a w =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr.rep,
      ctx.map UFrame.rep, a, w))))))))))))
  | .lineProd fr ctx a w y =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (fr.rep,
      ctx.map UFrame.rep, a, w, y)))))))))))))
  | .rtSumS sd c w =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (sd.rep, c,
      w)))))))))))))

instance : HasSize SData := ⟨fun sd => size sd.rep⟩
instance : Enc SData := ⟨fun sd => Enc.toV sd.rep⟩
instance : HasSize PTab := ⟨fun t => size t.rep⟩
instance : Enc PTab := ⟨fun t => Enc.toV t.rep⟩
instance : HasSize UFrame := ⟨fun fr => size fr.rep⟩
instance : Enc UFrame := ⟨fun fr => Enc.toV fr.rep⟩
set_option synthInstance.maxSize 4000 in
instance : HasSize UNode := ⟨fun n => size n.rep⟩
set_option synthInstance.maxSize 4000 in
instance : Enc UNode := ⟨fun n => Enc.toV n.rep⟩

instance instCarriedSData : Carried SData := ⟨fun sd => by exact Carried.le sd.rep⟩
instance instCarriedPTab : Carried PTab := ⟨fun t => by exact Carried.le t.rep⟩
set_option synthInstance.maxSize 2000 in
instance instCarriedUFrame : Carried UFrame := ⟨fun fr => by exact Carried.le fr.rep⟩
set_option synthInstance.maxSize 4000 in
instance instCarriedUNode : Carried UNode := ⟨fun n => by exact Carried.le n.rep⟩

/-! ### The uniform machine -/

/-- The pad needed before expanding `n`: `2^{cp · λ}` at an amplified `znf` node. -/
def needU (cp : ℕ) : UNode → ℕ
  | .znf ks (fr :: _) => if ampOKU ks fr then 2 ^ (cp * lamFr fr) else 0
  | _ => 0

/-- The uniform machine: decode the shape, emit the program of `top x0 sd`. -/
def UM (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapIn (fun w => top x0 (decodeShape w)) ((uTree c1).emitM (needU cp) onats)

/-- The time bound of `thm:rcsp-sqrt`: `2^{c L / √log₂(2 + L/B)}`. -/
noncomputable def TsqU (c : ℝ) (S : RingCSPSpec.Shape) : ℝ :=
  (2 : ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)))

/-- The algorithm (the program of `UM`). -/
def algU (c1 x0 : ℕ) : RingCSPSpec.Alg := fun S => (progU c1 x0 (sdata S)).map (toInstr S)

end RingCSP.Unif
