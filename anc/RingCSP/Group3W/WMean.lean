module

public import RingCSP.Group3W.WTreeDefs
public import RingCSP.Alg.NodeMean

@[expose] public section

namespace RingCSP.Group3W

open RingCSP.Rcsp RingCSP.Front RingCSP.Alg

variable {R : Type} [CommRing R]

/-- The vertex functions of the base instance. -/
def wbaseF (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : ℕ → (ℕ → ℕ) → R :=
  match fr with
  | .gen G _ _ => (CG_rt G.scopes (wfnR (R := R) G)).F
  | .amp T s _ pi => (ampBase pi.length (tbl T) (lamOf T) s.testBit env).F

/-- The base instance (`CG_rt` of the item tables, or `ampBase`). -/
def wbaseCG (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : CG R := ⟨fr.bN, fr.bD, wbaseF fr env⟩

/-- The instance merged into lines. -/
def wlineCG (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : CG R := cmerge (wbaseCG fr env) fr.g fr.mu

/-- The instance merged into classes. -/
def wframeCG (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : CG R := cmerge (wlineCG fr env) fr.K fr.piF

/-- The oracle answers below a context. -/
def wenvCtx : Ctx → ℕ → (ℕ → ℕ) → R
  | [] => fun _ _ => 0
  | fr :: ctx => (wframeCG fr (wenvCtx ctx)).F

/-- The meaning of a node in the weighted tree (see `NodeMean.lean`). -/
noncomputable def wmean : Node → R
  | .leaf v => (v : R)
  | .root ks G => if rootOK ks then (CG_rt G.scopes (wfnR (R := R) G)).Z else 0
  | .znf _ [] => 0
  | .znf _ (fr :: ctx) => (wframeCG fr (wenvCtx ctx)).Z
  | .sigma ks s ctx =>
    match ks, ctx with
    | K' :: _, fr :: ctx' =>
      if 1 ≤ K' then
        (ampBase (K' ^ 6) (tbl (tableOf fr.K fr.d)) (lamOf (tableOf fr.K fr.d)) s.testBit
          (wenvCtx (fr :: ctx'))).Z
      else 0
    | _, _ => 0
  | .bfProd _ [] => 0
  | .bfProd y (fr :: ctx) =>
    ∏ a ∈ Finset.range fr.K,
      wenvCtx (fr :: ctx) a (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) y a)
  | .classSum fr ctx A z => (wframeCG fr (wenvCtx ctx)).F A (getL z)
  | .classProd fr ctx A z y =>
    ∏ a ∈ (Finset.range fr.g).filter (fun a => fr.piF a = A),
      (wlineCG fr (wenvCtx ctx)).F a
        ((wlineCG fr (wenvCtx (R := R) ctx)).mview fr.piF A (getL z) y a)
  | .lineSum fr ctx a w => (wlineCG fr (wenvCtx ctx)).F a (getL w)
  | .lineProd fr ctx a w y =>
    ∏ v ∈ (Finset.range fr.bN).filter (fun v => fr.mu v = a),
      (wbaseCG fr (wenvCtx ctx)).F v
        ((wbaseCG fr (wenvCtx (R := R) ctx)).mview fr.mu a (getL w) y v)
  | .rtSum G c w => (CG_rt G.scopes (wfnR (R := R) G)).F c (getL w)

/-! ### Frozen `rfl` interface -/

theorem wbaseCG_gen (G : RCNF) (K : ℕ) (pi : List ℕ) (env : ℕ → (ℕ → ℕ) → R) :
    wbaseCG (Frame.gen G K pi) env = CG_rt G.scopes (wfnR (R := R) G) := rfl

theorem wbaseCG_amp (T : List (List ℕ)) (s K : ℕ) (pi : List ℕ) (env : ℕ → (ℕ → ℕ) → R) :
    wbaseCG (Frame.amp T s K pi) env = ampBase pi.length (tbl T) (lamOf T) s.testBit env := rfl

theorem wframeCG_eq (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) :
    wframeCG fr env = twoMerge (wbaseCG fr env) fr.g fr.mu fr.K fr.piF := rfl

theorem wbaseCG_N (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : (wbaseCG fr env).N = fr.bN := rfl
theorem wbaseCG_d (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : (wbaseCG fr env).d = fr.bD := rfl
theorem wlineCG_N (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : (wlineCG fr env).N = fr.g := rfl
theorem wlineCG_d (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : (wlineCG fr env).d = fr.lineD := rfl
theorem wframeCG_N (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : (wframeCG fr env).N = fr.K := rfl
theorem wframeCG_d (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) : (wframeCG fr env).d = fr.d := rfl

theorem wbaseCG_mview (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) :
    (wbaseCG fr env).mview = fr.baseShape.mview := rfl
theorem wlineCG_mview (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) :
    (wlineCG fr env).mview = fr.lineShape.mview := rfl
theorem wframeCG_mview (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) :
    (wframeCG fr env).mview = fr.shape.mview := rfl
theorem wframeCG_cdProd (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) :
    (wframeCG fr env).cdProd = fr.shape.cdProd := rfl

theorem wenvCtx_cons (fr : Frame) (ctx : Ctx) :
    wenvCtx (R := R) (fr :: ctx) = (wframeCG fr (wenvCtx ctx)).F := rfl

end RingCSP.Group3W
