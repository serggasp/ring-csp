module

public import RingCSP.Alg.NodeDefs

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front

variable {R : Type} [CommRing R]

namespace Frame

/-- The vertex functions of the base instance. -/
def baseF (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : ℕ → (ℕ → ℕ) → R :=
  match fr with
  | .gen G _ _ => (CG_rt G.scopes (G.fn (R := R))).F
  | .amp T s _ pi => (ampBase pi.length (tbl T) (lamOf T) s.testBit env).F

/-- The base instance (`CG_rt` or `ampBase`). -/
def baseCG (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : CG R := ⟨fr.bN, fr.bD, fr.baseF env⟩

/-- The instance merged into lines. -/
def lineCG (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : CG R := cmerge (fr.baseCG env) fr.g fr.mu

/-- The instance merged into classes. -/
def frameCG (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : CG R := cmerge (fr.lineCG env) fr.K fr.piF

end Frame

/-- The oracle answers below a context: the vertex functions of the head frame's class
instance. -/
def envCtx : Ctx → ℕ → (ℕ → ℕ) → R
  | [] => fun _ _ => 0
  | fr :: ctx => (fr.frameCG (envCtx ctx)).F

namespace Node

/-- The meaning of a node (see the header). -/
noncomputable def mean : Node → R
  | leaf v => (v : R)
  | root ks G => if rootOK ks then (CG_rt G.scopes (G.fn (R := R))).Z else 0
  | znf _ [] => 0
  | znf _ (fr :: ctx) => (fr.frameCG (envCtx ctx)).Z
  | sigma ks s ctx =>
    match ks, ctx with
    | K' :: _, fr :: ctx' =>
      if 1 ≤ K' then
        (ampBase (K' ^ 6) (tbl (tableOf fr.K fr.d)) (lamOf (tableOf fr.K fr.d)) s.testBit
          (envCtx (fr :: ctx'))).Z
      else 0
    | _, _ => 0
  | bfProd _ [] => 0
  | bfProd y (fr :: ctx) =>
    ∏ a ∈ Finset.range fr.K,
      envCtx (fr :: ctx) a (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) y a)
  | classSum fr ctx A z => (fr.frameCG (envCtx ctx)).F A (getL z)
  | classProd fr ctx A z y =>
    ∏ a ∈ (Finset.range fr.g).filter (fun a => fr.piF a = A),
      (fr.lineCG (envCtx ctx)).F a ((fr.lineCG (envCtx (R := R) ctx)).mview fr.piF A (getL z) y a)
  | lineSum fr ctx a w => (fr.lineCG (envCtx ctx)).F a (getL w)
  | lineProd fr ctx a w y =>
    ∏ v ∈ (Finset.range fr.bN).filter (fun v => fr.mu v = a),
      (fr.baseCG (envCtx ctx)).F v ((fr.baseCG (envCtx (R := R) ctx)).mview fr.mu a (getL w) y v)
  | rtSum G c w => (CG_rt G.scopes (G.fn (R := R))).F c (getL w)

end Node

/-! ### Frozen `rfl` interface -/

namespace Frame

theorem baseCG_gen (G : RCNF) (K : ℕ) (pi : List ℕ) (env : ℕ → (ℕ → ℕ) → R) :
    (Frame.gen G K pi).baseCG env = CG_rt G.scopes (G.fn (R := R)) := rfl

theorem baseCG_amp (T : List (List ℕ)) (s K : ℕ) (pi : List ℕ) (env : ℕ → (ℕ → ℕ) → R) :
    (Frame.amp T s K pi).baseCG env = ampBase pi.length (tbl T) (lamOf T) s.testBit env := rfl

theorem frameCG_eq (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) :
    fr.frameCG env = twoMerge (fr.baseCG env) fr.g fr.mu fr.K fr.piF := rfl

theorem baseCG_N (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : (fr.baseCG env).N = fr.bN := rfl
theorem baseCG_d (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : (fr.baseCG env).d = fr.bD := rfl
theorem lineCG_N (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : (fr.lineCG env).N = fr.g := rfl
theorem lineCG_d (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : (fr.lineCG env).d = fr.lineD := rfl
theorem frameCG_N (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : (fr.frameCG env).N = fr.K := rfl
theorem frameCG_d (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : (fr.frameCG env).d = fr.d := rfl

theorem baseCG_mview (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) :
    (fr.baseCG env).mview = fr.baseShape.mview := rfl
theorem lineCG_mview (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) :
    (fr.lineCG env).mview = fr.lineShape.mview := rfl
theorem frameCG_mview (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) :
    (fr.frameCG env).mview = fr.shape.mview := rfl
theorem frameCG_cdProd (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) :
    (fr.frameCG env).cdProd = fr.shape.cdProd := rfl

end Frame

theorem envCtx_cons (fr : Frame) (ctx : Ctx) :
    envCtx (R := R) (fr :: ctx) = (fr.frameCG (envCtx ctx)).F := rfl

end RingCSP.Alg
