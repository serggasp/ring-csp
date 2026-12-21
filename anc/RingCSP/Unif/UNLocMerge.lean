module

public import RingCSP.Unif.UNodeMean
public import RingCSP.Alg.NodeLocalMerge
public import RingCSP.Alg.CMergeZ

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

variable {R : Type} [CommRing R] (env : UO → R) (c1 : ℕ)

private theorem UNLocMerge_mean_oracleNode (ctx : UCtx) (A : ℕ) (z : List ℕ) :
    UNode.mean env (UNode.oracleNode ctx A z) = envCtxU env ctx A (getL z) := by
  cases ctx with
  | nil => simp [UNode.oracleNode, UNode.mean, envCtxU]
  | cons fr ctx => rfl

private theorem UNLocMerge_mean_vertexNode (fr : UFrame) (ctx : UCtx) (v : ℕ) (w : List ℕ) :
    UNode.mean env (UNode.vertexNode fr ctx v w) = (fr.baseCG env (envCtxU env ctx)).F v (getL w) := by
  cases fr with
  | gen sd K pi => rfl
  | amp T s tab K pi =>
    by_cases h1 : v < pi.length * pi.length
    · have h0 : ∀ b, pi.length * pi.length ≤ b →
          cellViewN pi.length (tbl T) (oU tab pi.length s) v (getL w) b = 0 := by
        intro b hb
        simp only [cellViewN]
        rw [if_neg (fun h => absurd h.1 (not_lt.mpr hb))]
      simp only [UNode.vertexNode, h1, ↓reduceIte]
      rw [UNLocMerge_mean_oracleNode, getL_listOf _ _ h0]
      rw [UFrame.baseCG_amp]
      dsimp only [ampBaseU, CG_exp]
      simp only [h1, ↓reduceIte]
      rfl
    · by_cases h2 : v < pi.length * pi.length + nRect pi.length
      · simp only [UNode.vertexNode, UNode.mean, UFrame.baseCG_amp, ampBaseU, CG_exp, h1, h2,
          ↓reduceIte]
        rfl
      · simp only [UNode.vertexNode, UNode.mean, UFrame.baseCG_amp, ampBaseU, CG_exp, h1, h2,
          ↓reduceIte]
        rfl

private theorem UNLocMerge_prod_members (N A : ℕ) (μ : ℕ → ℕ) (f : ℕ → R) :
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

theorem localRec_bfProd (y : ℕ) (ctx : UCtx) :
    (uTree c1).LocalRec env (UNode.mean env) (.bfProd y ctx) := by
  cases ctx with
  | nil =>
    show UNode.mean env (UNode.bfProd y []) = ((UNode.cval (UNode.bfProd y []) : ℤ) : R)
    simp [UNode.mean, UNode.cval]
  | cons fr ctx =>
    show _ = ∏ k ∈ Finset.range fr.K, UNode.mean env (UNode.child c1 (UNode.bfProd y (fr :: ctx)) k)
    refine Finset.prod_congr rfl fun k _ => ?_
    have h0 : ∀ b, fr.K ≤ b → (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) y k) b = 0 := fun b hb =>
      mview_eq_zero fr.shape (fun _ => 0) 0 (fun _ => 0) y k b (Or.inl hb)
    show _ = UNode.mean env (UNode.oracleNode (fr :: ctx) k
      (listOf fr.K (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) y k)))
    rw [UNLocMerge_mean_oracleNode, getL_listOf fr.K _ h0]

theorem localRec_classSum (fr : UFrame) (ctx : UCtx) (A : ℕ) (z : List ℕ) :
    (uTree c1).LocalRec env (UNode.mean env) (.classSum fr ctx A z) := by
  show UNode.mean env (UNode.classSum fr ctx A z) = ∑ k ∈ Finset.range (fr.d A A),
    UNode.mean env (UNode.child c1 (UNode.classSum fr ctx A z) k)
  rfl

theorem localRec_classProd (fr : UFrame) (ctx : UCtx) (A : ℕ) (z : List ℕ) (y : ℕ) :
    (uTree c1).LocalRec env (UNode.mean env) (.classProd fr ctx A z y) := by
  show UNode.mean env (UNode.classProd fr ctx A z y) =
    ∏ k ∈ Finset.range (members fr.g fr.piF A).length,
      UNode.mean env (UNode.child c1 (UNode.classProd fr ctx A z y) k)
  have hc : ∀ k, UNode.mean env (UNode.child c1 (UNode.classProd fr ctx A z y) k) =
      (fr.lineCG env (envCtxU env ctx)).F ((members fr.g fr.piF A).getD k 0)
        ((fr.lineCG env (envCtxU env ctx)).mview fr.piF A (getL z) y
          ((members fr.g fr.piF A).getD k 0)) := by
    intro k
    set m := (members fr.g fr.piF A).getD k 0 with hm
    have h0 : ∀ b, fr.g ≤ b → (fr.lineShape.mview fr.piF A (getL z) y m) b = 0 := fun b hb =>
      mview_eq_zero fr.lineShape fr.piF A (getL z) y m b (Or.inl hb)
    show (fr.lineCG env (envCtxU env ctx)).F m
      (getL (listOf fr.g (fr.lineShape.mview fr.piF A (getL z) y m))) = _
    exact congrArg ((fr.lineCG env (envCtxU env ctx)).F m) (getL_listOf fr.g _ h0)
  show ∏ a ∈ (Finset.range fr.g).filter (fun a => fr.piF a = A),
      (fr.lineCG env (envCtxU env ctx)).F a
        ((fr.lineCG env (envCtxU env ctx)).mview fr.piF A (getL z) y a) = _
  simp only [hc]
  exact UNLocMerge_prod_members fr.g A fr.piF (fun a =>
    (fr.lineCG env (envCtxU env ctx)).F a
      ((fr.lineCG env (envCtxU env ctx)).mview fr.piF A (getL z) y a))

theorem localRec_lineSum (fr : UFrame) (ctx : UCtx) (a : ℕ) (w : List ℕ) :
    (uTree c1).LocalRec env (UNode.mean env) (.lineSum fr ctx a w) := by
  show UNode.mean env (UNode.lineSum fr ctx a w) = ∑ k ∈ Finset.range (fr.lineD a a),
    UNode.mean env (UNode.child c1 (UNode.lineSum fr ctx a w) k)
  rfl

theorem localRec_lineProd (fr : UFrame) (ctx : UCtx) (a : ℕ) (w : List ℕ) (y : ℕ) :
    (uTree c1).LocalRec env (UNode.mean env) (.lineProd fr ctx a w y) := by
  show UNode.mean env (UNode.lineProd fr ctx a w y) =
    ∏ k ∈ Finset.range (members fr.bN fr.mu a).length,
      UNode.mean env (UNode.child c1 (UNode.lineProd fr ctx a w y) k)
  have hc : ∀ k, UNode.mean env (UNode.child c1 (UNode.lineProd fr ctx a w y) k) =
      (fr.baseCG env (envCtxU env ctx)).F ((members fr.bN fr.mu a).getD k 0)
        ((fr.baseCG env (envCtxU env ctx)).mview fr.mu a (getL w) y
          ((members fr.bN fr.mu a).getD k 0)) := by
    intro k
    set m := (members fr.bN fr.mu a).getD k 0 with hm
    have h0 : ∀ b, fr.bN ≤ b → (fr.baseShape.mview fr.mu a (getL w) y m) b = 0 := fun b hb =>
      mview_eq_zero fr.baseShape fr.mu a (getL w) y m b (Or.inl hb)
    show UNode.mean env
      (UNode.vertexNode fr ctx m (listOf fr.bN (fr.baseShape.mview fr.mu a (getL w) y m))) = _
    refine (UNLocMerge_mean_vertexNode env fr ctx m _).trans ?_
    exact congrArg ((fr.baseCG env (envCtxU env ctx)).F m) (getL_listOf fr.bN _ h0)
  show ∏ v ∈ (Finset.range fr.bN).filter (fun v => fr.mu v = a),
      (fr.baseCG env (envCtxU env ctx)).F v
        ((fr.baseCG env (envCtxU env ctx)).mview fr.mu a (getL w) y v) = _
  simp only [hc]
  exact UNLocMerge_prod_members fr.bN a fr.mu (fun v =>
    (fr.baseCG env (envCtxU env ctx)).F v
      ((fr.baseCG env (envCtxU env ctx)).mview fr.mu a (getL w) y v))

end RingCSP.Unif
