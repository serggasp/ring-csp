module

public import RingCSP.UnifSeg.SNodeMean
public import RingCSP.Unif.UNLocLeaf
public import RingCSP.Unif.UNLocMerge

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

variable {R : Type} [CommRing R] (env : UO → R) (c1 cp : ℕ)

private theorem SNLocBasic_mean_oracleNode (ctx : SCtx) (A : ℕ) (z : List ℕ) :
    SNode.mean env (SNode.oracleNode ctx A z) = envCtxS env ctx A (getL z) := by
  cases ctx with
  | nil => simp [SNode.oracleNode, SNode.mean, envCtxS]
  | cons fr ctx => rfl

private theorem SNLocBasic_mean_vertexNode (fr : SFrame) (ctx : SCtx) (v : ℕ) (w : List ℕ) :
    SNode.mean env (SNode.vertexNode fr ctx v w) = (fr.baseCG env (envCtxS env ctx)).F v (getL w) := by
  cases fr with
  | gen sd K pi => rfl
  | amp T s st K pi =>
    by_cases h1 : v < pi.length * pi.length
    · have h0 : ∀ b, pi.length * pi.length ≤ b →
          cellViewN pi.length (tbl T) (oS' st pi.length s) v (getL w) b = 0 := by
        intro b hb
        simp only [cellViewN]
        rw [if_neg (fun h => absurd h.1 (not_lt.mpr hb))]
      simp only [SNode.vertexNode, h1, ↓reduceIte]
      rw [SNLocBasic_mean_oracleNode, getL_listOf _ _ h0]
      rw [SFrame.baseCG_amp]
      dsimp only [ampBaseS, CG_exp]
      simp only [h1, ↓reduceIte]
      rfl
    · by_cases h2 : v < pi.length * pi.length + nRect pi.length
      · simp only [SNode.vertexNode, SNode.mean, SFrame.baseCG_amp, ampBaseS, CG_exp, h1, h2,
          ↓reduceIte]
        rfl
      · simp only [SNode.vertexNode, SNode.mean, SFrame.baseCG_amp, ampBaseS, CG_exp, h1, h2,
          ↓reduceIte]
        rfl

private theorem SNLocBasic_prod_members (N A : ℕ) (μ : ℕ → ℕ) (f : ℕ → R) :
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

/-- **N01.** -/
theorem localRecS_cst (v : ℤ) : (uTreeS c1 cp).LocalRec env (SNode.mean env) (.cst v) := by
  simp only [UTree.LocalRec, uTreeS, SNode.kind, SNode.cval, SNode.mean]

theorem localRecS_ev (q : UO) : (uTreeS c1 cp).LocalRec env (SNode.mean env) (.ev q) := by
  simp only [UTree.LocalRec, uTreeS, SNode.kind, SNode.evq, SNode.mean]

theorem localRecS_bfAll (sd : SData) : (uTreeS c1 cp).LocalRec env (SNode.mean env) (.bfAll sd) := by
  simp only [UTree.LocalRec, uTreeS, SNode.kind, SNode.arity, SNode.child, SNode.mean]

theorem localRecS_bfAsg (sd : SData) (φ : ℕ) : (uTreeS c1 cp).LocalRec env (SNode.mean env) (.bfAsg sd φ) := by
  simp only [UTree.LocalRec, uTreeS, SNode.kind, SNode.arity, SNode.child, SNode.mean]

theorem localRecS_rtSumS (sd : SData) (c : ℕ) (w : List ℕ) : (uTreeS c1 cp).LocalRec env (SNode.mean env) (.rtSumS sd c w) := by
  simp only [UTree.LocalRec, uTreeS, SNode.kind, SNode.arity, SNode.child, SNode.mean, CG_rtS]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem localRecS_bfProd (y : ℕ) (ctx : SCtx) : (uTreeS c1 cp).LocalRec env (SNode.mean env) (.bfProd y ctx) := by
  cases ctx with
  | nil =>
    show SNode.mean env (SNode.bfProd y []) = ((SNode.cval (SNode.bfProd y []) : ℤ) : R)
    simp [SNode.mean, SNode.cval]
  | cons fr ctx =>
    show _ = ∏ k ∈ Finset.range fr.K, SNode.mean env (SNode.child c1 cp (SNode.bfProd y (fr :: ctx)) k)
    refine Finset.prod_congr rfl fun k _ => ?_
    have h0 : ∀ b, fr.K ≤ b → (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) y k) b = 0 := fun b hb =>
      mview_eq_zero fr.shape (fun _ => 0) 0 (fun _ => 0) y k b (Or.inl hb)
    show _ = SNode.mean env (SNode.oracleNode (fr :: ctx) k
      (listOf fr.K (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) y k)))
    rw [SNLocBasic_mean_oracleNode, getL_listOf fr.K _ h0]

theorem localRecS_classSum (fr : SFrame) (ctx : SCtx) (A : ℕ) (z : List ℕ) :
    (uTreeS c1 cp).LocalRec env (SNode.mean env) (.classSum fr ctx A z) := by
  show SNode.mean env (SNode.classSum fr ctx A z) = ∑ k ∈ Finset.range (fr.d A A),
    SNode.mean env (SNode.child c1 cp (SNode.classSum fr ctx A z) k)
  rfl

theorem localRecS_classProd (fr : SFrame) (ctx : SCtx) (A : ℕ) (z : List ℕ) (y : ℕ) :
    (uTreeS c1 cp).LocalRec env (SNode.mean env) (.classProd fr ctx A z y) := by
  show SNode.mean env (SNode.classProd fr ctx A z y) =
    ∏ k ∈ Finset.range (members fr.g fr.piF A).length,
      SNode.mean env (SNode.child c1 cp (SNode.classProd fr ctx A z y) k)
  have hc : ∀ k, SNode.mean env (SNode.child c1 cp (SNode.classProd fr ctx A z y) k) =
      (fr.lineCG env (envCtxS env ctx)).F ((members fr.g fr.piF A).getD k 0)
        ((fr.lineCG env (envCtxS env ctx)).mview fr.piF A (getL z) y
          ((members fr.g fr.piF A).getD k 0)) := by
    intro k
    set m := (members fr.g fr.piF A).getD k 0 with hm
    have h0 : ∀ b, fr.g ≤ b → (fr.lineShape.mview fr.piF A (getL z) y m) b = 0 := fun b hb =>
      mview_eq_zero fr.lineShape fr.piF A (getL z) y m b (Or.inl hb)
    show (fr.lineCG env (envCtxS env ctx)).F m
      (getL (listOf fr.g (fr.lineShape.mview fr.piF A (getL z) y m))) = _
    exact congrArg ((fr.lineCG env (envCtxS env ctx)).F m) (getL_listOf fr.g _ h0)
  show ∏ a ∈ (Finset.range fr.g).filter (fun a => fr.piF a = A),
      (fr.lineCG env (envCtxS env ctx)).F a
        ((fr.lineCG env (envCtxS env ctx)).mview fr.piF A (getL z) y a) = _
  simp only [hc]
  exact SNLocBasic_prod_members fr.g A fr.piF (fun a =>
    (fr.lineCG env (envCtxS env ctx)).F a
      ((fr.lineCG env (envCtxS env ctx)).mview fr.piF A (getL z) y a))

theorem localRecS_lineSum (fr : SFrame) (ctx : SCtx) (a : ℕ) (w : List ℕ) :
    (uTreeS c1 cp).LocalRec env (SNode.mean env) (.lineSum fr ctx a w) := by
  show SNode.mean env (SNode.lineSum fr ctx a w) = ∑ k ∈ Finset.range (fr.lineD a a),
    SNode.mean env (SNode.child c1 cp (SNode.lineSum fr ctx a w) k)
  rfl

theorem localRecS_lineProd (fr : SFrame) (ctx : SCtx) (a : ℕ) (w : List ℕ) (y : ℕ) :
    (uTreeS c1 cp).LocalRec env (SNode.mean env) (.lineProd fr ctx a w y) := by
  show SNode.mean env (SNode.lineProd fr ctx a w y) =
    ∏ k ∈ Finset.range (members fr.bN fr.mu a).length,
      SNode.mean env (SNode.child c1 cp (SNode.lineProd fr ctx a w y) k)
  have hc : ∀ k, SNode.mean env (SNode.child c1 cp (SNode.lineProd fr ctx a w y) k) =
      (fr.baseCG env (envCtxS env ctx)).F ((members fr.bN fr.mu a).getD k 0)
        ((fr.baseCG env (envCtxS env ctx)).mview fr.mu a (getL w) y
          ((members fr.bN fr.mu a).getD k 0)) := by
    intro k
    set m := (members fr.bN fr.mu a).getD k 0 with hm
    have h0 : ∀ b, fr.bN ≤ b → (fr.baseShape.mview fr.mu a (getL w) y m) b = 0 := fun b hb =>
      mview_eq_zero fr.baseShape fr.mu a (getL w) y m b (Or.inl hb)
    show SNode.mean env
      (SNode.vertexNode fr ctx m (listOf fr.bN (fr.baseShape.mview fr.mu a (getL w) y m))) = _
    refine (SNLocBasic_mean_vertexNode env fr ctx m _).trans ?_
    exact congrArg ((fr.baseCG env (envCtxS env ctx)).F m) (getL_listOf fr.bN _ h0)
  show ∏ v ∈ (Finset.range fr.bN).filter (fun v => fr.mu v = a),
      (fr.baseCG env (envCtxS env ctx)).F v
        ((fr.baseCG env (envCtxS env ctx)).mview fr.mu a (getL w) y v) = _
  simp only [hc]
  exact SNLocBasic_prod_members fr.bN a fr.mu (fun v =>
    (fr.baseCG env (envCtxS env ctx)).F v
      ((fr.baseCG env (envCtxS env ctx)).mview fr.mu a (getL w) y v))

end RingCSP.UnifSeg
