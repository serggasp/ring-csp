module

public import RingCSP.UnifSeg.SNodeDefs
public import RingCSP.Unif.UNodeMean

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

variable {R : Type} [CommRing R] (env : UO → R)

namespace SFrame

/-- The vertex functions of the base instance. -/
def baseF (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R) : ℕ → (ℕ → ℕ) → R :=
  match fr with
  | .gen sd _ _ => (CG_rtS sd env).F
  | .amp T s st _ pi => (ampBaseS T st pi.length s envC).F

/-- The base instance. -/
def baseCG (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R) : CG R := ⟨fr.bN, fr.bD, fr.baseF env envC⟩

/-- The instance merged into lines. -/
def lineCG (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R) : CG R :=
  cmerge (fr.baseCG env envC) fr.g fr.mu

/-- The instance merged into classes. -/
def frameCG (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R) : CG R :=
  cmerge (fr.lineCG env envC) fr.K fr.piF

end SFrame

/-- The class functions of the head frame of a context. -/
def envCtxS : SCtx → ℕ → (ℕ → ℕ) → R
  | [] => fun _ _ => 0
  | fr :: ctx => (fr.frameCG env (envCtxS ctx)).F

namespace SNode

/-- The meaning of a node in `R`. -/
noncomputable def mean : SNode → R
  | cst v => (v : R)
  | ev q => env q
  | bfAll sd =>
    ∑ φ ∈ Finset.range sd.dom.prod, ∏ c ∈ Finset.range sd.sc.length, env (bfQuery sd φ c)
  | bfAsg sd φ => ∏ c ∈ Finset.range sd.sc.length, env (bfQuery sd φ c)
  | root ks _ sd => if rootOKS ks then (CG_rtS sd env).Z else 0
  | znf _ _ [] => 0
  | znf _ _ (fr :: ctx) => (fr.frameCG env (envCtxS env ctx)).Z
  | ampSum _ _ _ [] => 0
  | ampSum ks _ st (fr :: ctx) =>
    ∑ s ∈ Finset.range (st.NC ^ nRect (hG ks)),
      if sigOKS ks (fr :: ctx) then
        (ampBaseS (tableOf fr.K fr.d) st (hG ks) s (envCtxS env (fr :: ctx))).Z
      else 0
  | sigma ks _ st s ctx =>
    match ctx with
    | fr :: ctx' =>
      if sigOKS ks (fr :: ctx') then
        (ampBaseS (tableOf fr.K fr.d) st (hG ks) s (envCtxS env (fr :: ctx'))).Z
      else 0
    | [] => 0
  | bfProd _ [] => 0
  | bfProd y (fr :: ctx) =>
    ∏ a ∈ Finset.range fr.K,
      envCtxS env (fr :: ctx) a (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) y a)
  | classSum fr ctx A z => (fr.frameCG env (envCtxS env ctx)).F A (getL z)
  | classProd fr ctx A z y =>
    ∏ a ∈ (Finset.range fr.g).filter (fun a => fr.piF a = A),
      (fr.lineCG env (envCtxS env ctx)).F a
        ((fr.lineCG env (envCtxS env ctx)).mview fr.piF A (getL z) y a)
  | lineSum fr ctx a w => (fr.lineCG env (envCtxS env ctx)).F a (getL w)
  | lineProd fr ctx a w y =>
    ∏ v ∈ (Finset.range fr.bN).filter (fun v => fr.mu v = a),
      (fr.baseCG env (envCtxS env ctx)).F v
        ((fr.baseCG env (envCtxS env ctx)).mview fr.mu a (getL w) y v)
  | rtSumS sd c w => (CG_rtS sd env).F c (getL w)

end SNode

/-- The pad of a level-`j` node suffices for every table width `w ≤ λ₀,i`, `i < j`. -/
def PadOK (cp x0 j : ℕ) (pad : List Unit) : Prop := ∀ i < j, 2 ^ (cp * lam0 x0 i) ≤ pad.length

/-! ### Frozen `rfl` interface -/

namespace SFrame

theorem baseCG_gen (sd : SData) (K : ℕ) (pi : List ℕ) (envC : ℕ → (ℕ → ℕ) → R) :
    (SFrame.gen sd K pi).baseCG env envC = CG_rtS sd env := rfl

theorem baseCG_amp (T : List (List ℕ)) (s : ℕ) (st : STab) (K : ℕ) (pi : List ℕ)
    (envC : ℕ → (ℕ → ℕ) → R) :
    (SFrame.amp T s st K pi).baseCG env envC = ampBaseS T st pi.length s envC := rfl

theorem frameCG_eq (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R) :
    fr.frameCG env envC = twoMerge (fr.baseCG env envC) fr.g fr.mu fr.K fr.piF := rfl

theorem baseCG_N (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R) : (fr.baseCG env envC).N = fr.bN := rfl

theorem baseCG_d (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R) : (fr.baseCG env envC).d = fr.bD := rfl

theorem lineCG_N (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R) : (fr.lineCG env envC).N = fr.g := rfl

theorem lineCG_d (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R) :
    (fr.lineCG env envC).d = fr.lineD := rfl

theorem frameCG_N (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R) : (fr.frameCG env envC).N = fr.K := rfl

theorem frameCG_d (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R) : (fr.frameCG env envC).d = fr.d := rfl

theorem baseCG_mview (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R) :
    (fr.baseCG env envC).mview = fr.baseShape.mview := rfl

theorem lineCG_mview (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R) :
    (fr.lineCG env envC).mview = fr.lineShape.mview := rfl

theorem frameCG_mview (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R) :
    (fr.frameCG env envC).mview = fr.shape.mview := rfl

end SFrame

theorem envCtxS_cons (fr : SFrame) (ctx : SCtx) :
    envCtxS env (fr :: ctx) = (fr.frameCG env (envCtxS env ctx)).F := rfl

end RingCSP.UnifSeg
