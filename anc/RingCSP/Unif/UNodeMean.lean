module

public import RingCSP.Unif.UNodeDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Alg

variable {R : Type} [CommRing R] (env : UO → R)

namespace UFrame

/-- The vertex functions of the base instance. -/
def baseF (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R) : ℕ → (ℕ → ℕ) → R :=
  match fr with
  | .gen sd _ _ => (CG_rtS sd env).F
  | .amp T s tab _ pi => (ampBaseU T tab pi.length s envC).F

/-- The base instance. -/
def baseCG (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R) : CG R := ⟨fr.bN, fr.bD, fr.baseF env envC⟩

/-- The instance merged into lines. -/
def lineCG (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R) : CG R :=
  cmerge (fr.baseCG env envC) fr.g fr.mu

/-- The instance merged into classes. -/
def frameCG (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R) : CG R :=
  cmerge (fr.lineCG env envC) fr.K fr.piF

end UFrame

/-- The class functions of the head frame of a context. -/
def envCtxU : UCtx → ℕ → (ℕ → ℕ) → R
  | [] => fun _ _ => 0
  | fr :: ctx => (fr.frameCG env (envCtxU ctx)).F

namespace UNode

/-- The meaning of a node in `R` (see the header). -/
noncomputable def mean : UNode → R
  | cst v => (v : R)
  | ev q => env q
  | bfAll sd =>
    ∑ φ ∈ Finset.range sd.dom.prod, ∏ c ∈ Finset.range sd.sc.length, env (bfQuery sd φ c)
  | bfAsg sd φ => ∏ c ∈ Finset.range sd.sc.length, env (bfQuery sd φ c)
  | root ks sd => if rootOKU ks then (CG_rtS sd env).Z else 0
  | znf _ [] => 0
  | znf _ (fr :: ctx) => (fr.frameCG env (envCtxU env ctx)).Z
  | ampSum _ _ [] => 0
  | ampSum ks tab (fr :: ctx) =>
    ∑ s ∈ Finset.range (tab.N ^ nRect (ks.headD (0, 0)).2),
      if sigOKU ks (fr :: ctx) then
        (ampBaseU (tableOf fr.K fr.d) tab (ks.headD (0, 0)).2 s (envCtxU env (fr :: ctx))).Z
      else 0
  | sigma ks tab s ctx =>
    match ctx with
    | fr :: ctx' =>
      if sigOKU ks (fr :: ctx') then
        (ampBaseU (tableOf fr.K fr.d) tab (ks.headD (0, 0)).2 s (envCtxU env (fr :: ctx'))).Z
      else 0
    | [] => 0
  | bfProd _ [] => 0
  | bfProd y (fr :: ctx) =>
    ∏ a ∈ Finset.range fr.K,
      envCtxU env (fr :: ctx) a (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) y a)
  | classSum fr ctx A z => (fr.frameCG env (envCtxU env ctx)).F A (getL z)
  | classProd fr ctx A z y =>
    ∏ a ∈ (Finset.range fr.g).filter (fun a => fr.piF a = A),
      (fr.lineCG env (envCtxU env ctx)).F a
        ((fr.lineCG env (envCtxU env ctx)).mview fr.piF A (getL z) y a)
  | lineSum fr ctx a w => (fr.lineCG env (envCtxU env ctx)).F a (getL w)
  | lineProd fr ctx a w y =>
    ∏ v ∈ (Finset.range fr.bN).filter (fun v => fr.mu v = a),
      (fr.baseCG env (envCtxU env ctx)).F v
        ((fr.baseCG env (envCtxU env ctx)).mview fr.mu a (getL w) y v)
  | rtSumS sd c w => (CG_rtS sd env).F c (getL w)

end UNode

/-- The modulus exponent `c1` is large enough: the machine's tables are right at every `λ ≥ 1`
(obtained from `piecesU_bits` and `piecesTab_eqU`). -/
def C1OK (c1 : ℕ) : Prop := ∀ lam : ℕ, 1 ≤ lam → (piecesTab c1 lam).EqU

/-! ### Frozen `rfl` interface -/

namespace UFrame

theorem baseCG_gen (sd : SData) (K : ℕ) (pi : List ℕ) (envC : ℕ → (ℕ → ℕ) → R) :
    (UFrame.gen sd K pi).baseCG env envC = CG_rtS sd env := rfl

theorem baseCG_amp (T : List (List ℕ)) (s : ℕ) (tab : PTab) (K : ℕ) (pi : List ℕ)
    (envC : ℕ → (ℕ → ℕ) → R) :
    (UFrame.amp T s tab K pi).baseCG env envC = ampBaseU T tab pi.length s envC := rfl

theorem frameCG_eq (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R) :
    fr.frameCG env envC = twoMerge (fr.baseCG env envC) fr.g fr.mu fr.K fr.piF := rfl

theorem baseCG_N (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R) : (fr.baseCG env envC).N = fr.bN := rfl
theorem baseCG_d (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R) : (fr.baseCG env envC).d = fr.bD := rfl
theorem lineCG_N (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R) : (fr.lineCG env envC).N = fr.g := rfl
theorem lineCG_d (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R) :
    (fr.lineCG env envC).d = fr.lineD := rfl
theorem frameCG_N (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R) : (fr.frameCG env envC).N = fr.K := rfl
theorem frameCG_d (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R) : (fr.frameCG env envC).d = fr.d := rfl
theorem baseCG_mview (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R) :
    (fr.baseCG env envC).mview = fr.baseShape.mview := rfl
theorem lineCG_mview (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R) :
    (fr.lineCG env envC).mview = fr.lineShape.mview := rfl
theorem frameCG_mview (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R) :
    (fr.frameCG env envC).mview = fr.shape.mview := rfl

end UFrame

theorem envCtxU_cons (fr : UFrame) (ctx : UCtx) :
    envCtxU env (fr :: ctx) = (fr.frameCG env (envCtxU env ctx)).F := rfl

end RingCSP.Unif
