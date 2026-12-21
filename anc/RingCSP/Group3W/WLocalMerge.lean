module

public import RingCSP.Group3W.WMean
public import RingCSP.Alg.NodeLocalMerge

@[expose] public section

namespace RingCSP.Group3W

open RingCSP.Rcsp RingCSP.Front RingCSP.Alg

variable {R : Type} [CommRing R]

/-- The product over the members of a class, as a product over the indices of the member list. -/
private theorem WLocalMerge_prod_members (N A : ℕ) (μ : ℕ → ℕ) (f : ℕ → R) :
    ∏ a ∈ (Finset.range N).filter (fun a => μ a = A), f a =
      ∏ k ∈ Finset.range (members N μ A).length, f ((members N μ A).getD k 0) := by
  have hnd : (members N μ A).Nodup := List.Nodup.filter _ (List.nodup_range)
  have hmem : ∀ a, a ∈ (Finset.range N).filter (fun a => μ a = A) ↔ a ∈ members N μ A := by
    intro a
    simp [members]
  have hget : ∀ a ∈ members N μ A, (members N μ A).getD ((members N μ A).idxOf a) 0 = a := by
    intro a ha
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr ha)]
    exact List.getElem_idxOf _
  refine Finset.prod_bij (fun a _ => (members N μ A).idxOf a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range]
    exact List.idxOf_lt_length_iff.mpr ((hmem a).mp ha)
  · intro a ha b hb hab
    rw [← hget a ((hmem a).mp ha), ← hget b ((hmem b).mp hb), hab]
  · intro k hk
    rw [Finset.mem_range] at hk
    have hk' : (members N μ A).getD k 0 ∈ members N μ A := by
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem _
    refine ⟨(members N μ A).getD k 0, (hmem _).mpr hk', ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    exact List.Nodup.idxOf_getElem hnd k hk
  · intro a ha
    rw [hget a ((hmem a).mp ha)]

theorem wmean_oracleNode (ctx : Ctx) (A : ℕ) (z : List ℕ) :
    wmean (R := R) (Node.oracleNode ctx A z) = wenvCtx ctx A (getL z) := by
  cases ctx with
  | nil => simp [Node.oracleNode, wmean, wenvCtx]
  | cons fr ctx => rfl

theorem wmean_vertexNode (fr : Frame) (ctx : Ctx) (v : ℕ) (w : List ℕ) :
    wmean (R := R) (Node.vertexNode fr ctx v w) = (wbaseCG fr (wenvCtx ctx)).F v (getL w) := by
  cases fr with
  | gen G K pi => rfl
  | amp T s K pi =>
    by_cases h1 : v < pi.length * pi.length
    · have h0 : ∀ b, pi.length * pi.length ≤ b →
          cellViewN pi.length (tbl T) (orientN pi.length s.testBit) v (getL w) b = 0 := by
        intro b hb
        simp only [cellViewN]
        rw [if_neg (fun h => absurd h.1 (not_lt.mpr hb))]
      simp only [Node.vertexNode, h1, ↓reduceIte]
      rw [wmean_oracleNode, getL_listOf _ _ h0]
      rw [wbaseCG_amp]
      dsimp only [ampBase, CG_exp]
      simp only [h1, ↓reduceIte]
      rfl
    · by_cases h2 : v < pi.length * pi.length + nRect pi.length
      · simp only [Node.vertexNode, wmean, wbaseCG_amp, ampBase, CG_exp, h1, h2,
          ↓reduceIte]
        rfl
      · simp only [Node.vertexNode, wmean, wbaseCG_amp, ampBase, CG_exp, h1, h2,
          ↓reduceIte]
        rfl

theorem wlocalRec_leaf (v : ℤ) : wTree.LocalRec (wmean (R := R)) (Node.leaf v) := by
  show wmean (Node.leaf v) = ((Node.leafVal (Node.leaf v) : ℤ) : R)
  rfl

theorem wlocalRec_rtSum (G : RCNF) (c : ℕ) (w : List ℕ) :
    wTree.LocalRec (wmean (R := R)) (Node.rtSum G c w) := by
  show wmean (Node.rtSum G c w) = ∑ k ∈ Finset.range (2 ^ (scopeL G.scopes c).length),
    wmean (wChild (Node.rtSum G c w) k)
  show (∑ y ∈ Finset.range (2 ^ (scopeL G.scopes c).length),
      if rtAgree G.scopes c (getL w) y then wfnR G c y else 0) = _
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [wChild, wmean, wLeaf, wfnR, Int.cast_ite, Int.cast_zero]

theorem wlocalRec_classSum (fr : Frame) (ctx : Ctx) (A : ℕ) (z : List ℕ) :
    wTree.LocalRec (wmean (R := R)) (Node.classSum fr ctx A z) := by
  show wmean (Node.classSum fr ctx A z) = ∑ k ∈ Finset.range (fr.d A A),
    wmean (wChild (Node.classSum fr ctx A z) k)
  rfl

theorem wlocalRec_classProd (fr : Frame) (ctx : Ctx) (A : ℕ) (z : List ℕ) (y : ℕ) :
    wTree.LocalRec (wmean (R := R)) (Node.classProd fr ctx A z y) := by
  show wmean (Node.classProd fr ctx A z y) = ∏ k ∈ Finset.range (members fr.g fr.piF A).length,
    wmean (wChild (Node.classProd fr ctx A z y) k)
  have hc : ∀ k, wmean (wChild (Node.classProd fr ctx A z y) k) =
      (wlineCG fr (wenvCtx (R := R) ctx)).F ((members fr.g fr.piF A).getD k 0)
        ((wlineCG fr (wenvCtx (R := R) ctx)).mview fr.piF A (getL z) y
          ((members fr.g fr.piF A).getD k 0)) := by
    intro k
    set m := (members fr.g fr.piF A).getD k 0 with hm
    have h0 : ∀ b, fr.g ≤ b → (fr.lineShape.mview fr.piF A (getL z) y m) b = 0 := fun b hb =>
      mview_eq_zero fr.lineShape fr.piF A (getL z) y m b (Or.inl hb)
    show (wlineCG fr (wenvCtx (R := R) ctx)).F m
      (getL (listOf fr.g (fr.lineShape.mview fr.piF A (getL z) y m))) = _
    exact congrArg ((wlineCG fr (wenvCtx (R := R) ctx)).F m) (getL_listOf fr.g _ h0)
  show ∏ a ∈ (Finset.range fr.g).filter (fun a => fr.piF a = A),
      (wlineCG fr (wenvCtx ctx)).F a ((wlineCG fr (wenvCtx ctx)).mview fr.piF A (getL z) y a) = _
  simp only [hc]
  exact WLocalMerge_prod_members fr.g A fr.piF (fun a =>
    (wlineCG fr (wenvCtx ctx)).F a ((wlineCG fr (wenvCtx ctx)).mview fr.piF A (getL z) y a))

theorem wlocalRec_lineSum (fr : Frame) (ctx : Ctx) (a : ℕ) (w : List ℕ) :
    wTree.LocalRec (wmean (R := R)) (Node.lineSum fr ctx a w) := by
  show wmean (Node.lineSum fr ctx a w) = ∑ k ∈ Finset.range (fr.lineD a a),
    wmean (wChild (Node.lineSum fr ctx a w) k)
  rfl

theorem wlocalRec_lineProd (fr : Frame) (ctx : Ctx) (a : ℕ) (w : List ℕ) (y : ℕ) :
    wTree.LocalRec (wmean (R := R)) (Node.lineProd fr ctx a w y) := by
  show wmean (Node.lineProd fr ctx a w y) = ∏ k ∈ Finset.range (members fr.bN fr.mu a).length,
    wmean (wChild (Node.lineProd fr ctx a w y) k)
  have hc : ∀ k, wmean (wChild (Node.lineProd fr ctx a w y) k) =
      (wbaseCG fr (wenvCtx (R := R) ctx)).F ((members fr.bN fr.mu a).getD k 0)
        ((wbaseCG fr (wenvCtx (R := R) ctx)).mview fr.mu a (getL w) y
          ((members fr.bN fr.mu a).getD k 0)) := by
    intro k
    set m := (members fr.bN fr.mu a).getD k 0 with hm
    have h0 : ∀ b, fr.bN ≤ b → (fr.baseShape.mview fr.mu a (getL w) y m) b = 0 := fun b hb =>
      mview_eq_zero fr.baseShape fr.mu a (getL w) y m b (Or.inl hb)
    show wmean (Node.vertexNode fr ctx m (listOf fr.bN (fr.baseShape.mview fr.mu a (getL w) y m)))
      = _
    refine (wmean_vertexNode fr ctx m _).trans ?_
    exact congrArg ((wbaseCG fr (wenvCtx (R := R) ctx)).F m) (getL_listOf fr.bN _ h0)
  show ∏ v ∈ (Finset.range fr.bN).filter (fun v => fr.mu v = a),
      (wbaseCG fr (wenvCtx ctx)).F v ((wbaseCG fr (wenvCtx ctx)).mview fr.mu a (getL w) y v) = _
  simp only [hc]
  exact WLocalMerge_prod_members fr.bN a fr.mu (fun v =>
    (wbaseCG fr (wenvCtx ctx)).F v ((wbaseCG fr (wenvCtx ctx)).mview fr.mu a (getL w) y v))

theorem wlocalRec_bfProd (y : ℕ) (ctx : Ctx) :
    wTree.LocalRec (wmean (R := R)) (Node.bfProd y ctx) := by
  cases ctx with
  | nil =>
    show wmean (Node.bfProd y []) = ((Node.leafVal (Node.bfProd y []) : ℤ) : R)
    simp [wmean, Node.leafVal]
  | cons fr ctx =>
    show _ = ∏ k ∈ Finset.range fr.K, wmean (wChild (Node.bfProd y (fr :: ctx)) k)
    refine Finset.prod_congr rfl fun k _ => ?_
    have h0 : ∀ b, fr.K ≤ b → (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) y k) b = 0 := fun b hb =>
      mview_eq_zero fr.shape (fun _ => 0) 0 (fun _ => 0) y k b (Or.inl hb)
    show _ = wmean (Node.oracleNode (fr :: ctx) k
      (listOf fr.K (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) y k)))
    rw [wmean_oracleNode, getL_listOf fr.K _ h0]

end RingCSP.Group3W
