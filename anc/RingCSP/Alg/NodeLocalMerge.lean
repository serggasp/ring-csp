module

public import RingCSP.Alg.NodeMean
public import RingCSP.Alg.CMergeZ

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front

variable {R : Type} [CommRing R]

theorem getL_listOf (N : ℕ) (w : ℕ → ℕ) (hw : ∀ b, N ≤ b → w b = 0) : getL (listOf N w) = w := by
  funext b
  unfold getL listOf
  by_cases hb : b < N
  · simp [List.getD_eq_getElem?_getD, hb]
  · rw [hw b (by omega)]
    simp [List.getD_eq_getElem?_getD, hb]

theorem mview_eq_zero {S : Type} (G : CG S) (μ : ℕ → ℕ) (A : ℕ) (z : ℕ → ℕ) (y a b : ℕ)
    (hb : G.N ≤ b ∨ b = a) : G.mview μ A z y a b = 0 := by
  rcases hb with hb | hb
  · have h1 : ¬ (b < G.N ∧ b ≠ a) := fun h => absurd hb (not_le.mpr h.1)
    simp only [CG.mview, h1, ite_false]
  · simp only [CG.mview, hb, ne_eq, not_true_eq_false, and_false, ite_false]

/-- Equivalence of the assignment types of two instances with the same `N` and the same sizes on
the edges (the sizes are cast along `hd`). -/
private def N04_asgEquiv (N : ℕ) (d d' : ℕ → ℕ → ℕ) (F : ℕ → (ℕ → ℕ) → R)
    (F' : ℕ → (ℕ → ℕ) → R)
    (hd : ∀ a b, a < b → b < N → d a b = d' a b) :
    (CG.mk N d F : CG R).Asg ≃ (CG.mk N d' F' : CG R).Asg where
  toFun x p := Fin.cast (hd p.1.1.val p.1.2.val (Fin.lt_def.mp p.2) p.1.2.isLt) (x p)
  invFun x p := Fin.cast (hd p.1.1.val p.1.2.val (Fin.lt_def.mp p.2) p.1.2.isLt).symm (x p)
  left_inv x := by
    funext p
    apply Fin.ext
    simp
  right_inv x := by
    funext p
    apply Fin.ext
    simp

private theorem N04_Z_aux (N : ℕ) (d d' : ℕ → ℕ → ℕ) (F F' : ℕ → (ℕ → ℕ) → R)
    (hd : ∀ a b, a < b → b < N → d a b = d' a b) (hF : ∀ a w, F a w = F' a w) :
    (CG.mk N d F : CG R).Z = (CG.mk N d' F' : CG R).Z := by
  have hval : ∀ (x : (CG.mk N d F : CG R).Asg) (a b : ℕ),
      (CG.mk N d' F' : CG R).val (N04_asgEquiv N d d' F F' hd x) a b =
        (CG.mk N d F : CG R).val x a b := by
    intro x a b
    unfold CG.val
    split_ifs with h
    · simp [N04_asgEquiv]
    · rfl
  show ∑ x : (CG.mk N d F : CG R).Asg, ∏ a : Fin N, F a ((CG.mk N d F : CG R).sym x a) =
    ∑ x : (CG.mk N d' F' : CG R).Asg, ∏ a : Fin N, F' a ((CG.mk N d' F' : CG R).sym x a)
  refine Fintype.sum_equiv (N04_asgEquiv N d d' F F' hd) _ _ (fun x => ?_)
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [hF]
  have hs : (CG.mk N d F : CG R).sym x a = (CG.mk N d' F' : CG R).sym (N04_asgEquiv N d d' F F' hd x) a :=
    funext fun b => (hval x _ _).symm
  rw [hs]

theorem CG_Z_congr (G G' : CG R) (hN : G.N = G'.N)
    (hd : ∀ a b, a < b → b < G.N → G.d a b = G'.d a b) (hF : ∀ a w, G.F a w = G'.F a w) :
    G.Z = G'.Z := by
  cases G with
  | mk N d F =>
  cases G' with
  | mk N' d' F' =>
  dsimp only at hN hd hF
  subst hN
  exact N04_Z_aux _ _ _ _ _ hd hF

theorem mean_oracleNode (ctx : Ctx) (A : ℕ) (z : List ℕ) :
    (Node.oracleNode ctx A z).mean (R := R) = envCtx ctx A (getL z) := by
  cases ctx with
  | nil => simp [Node.oracleNode, Node.mean, envCtx]
  | cons fr ctx => rfl

theorem mean_vertexNode (fr : Frame) (ctx : Ctx) (v : ℕ) (w : List ℕ) :
    (Node.vertexNode fr ctx v w).mean (R := R) = (fr.baseCG (envCtx ctx)).F v (getL w) := by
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
      rw [mean_oracleNode, getL_listOf _ _ h0]
      rw [Frame.baseCG_amp]
      dsimp only [ampBase, CG_exp]
      simp only [h1, ↓reduceIte]
      rfl
    · by_cases h2 : v < pi.length * pi.length + nRect pi.length
      · simp only [Node.vertexNode, Node.mean, Frame.baseCG_amp, ampBase, CG_exp, h1, h2,
          ↓reduceIte]
        rfl
      · simp only [Node.vertexNode, Node.mean, Frame.baseCG_amp, ampBase, CG_exp, h1, h2,
          ↓reduceIte]
        rfl

theorem localRec_leaf (v : ℤ) : rcspTree.LocalRec (Node.mean (R := R)) (Node.leaf v) := by
  show Node.mean (Node.leaf v) = ((Node.leafVal (Node.leaf v) : ℤ) : R)
  rfl

theorem localRec_rtSum (G : RCNF) (c : ℕ) (w : List ℕ) :
    rcspTree.LocalRec (Node.mean (R := R)) (Node.rtSum G c w) := by
  show Node.mean (Node.rtSum G c w) = ∑ k ∈ Finset.range (2 ^ (scopeL G.scopes c).length),
    Node.mean (Node.child (Node.rtSum G c w) k)
  show (∑ y ∈ Finset.range (2 ^ (scopeL G.scopes c).length),
      if rtAgree G.scopes c (getL w) y then RCNF.fn G c y else 0) = _
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Node.child, Node.mean, Node.rtLeaf, RCNF.fn]
  split_ifs <;> simp_all

theorem localRec_classSum (fr : Frame) (ctx : Ctx) (A : ℕ) (z : List ℕ) :
    rcspTree.LocalRec (Node.mean (R := R)) (Node.classSum fr ctx A z) := by
  show Node.mean (Node.classSum fr ctx A z) = ∑ k ∈ Finset.range (fr.d A A),
    Node.mean (Node.child (Node.classSum fr ctx A z) k)
  rfl

/-- The product over the members of a class, as a product over the indices of the member list. -/
private theorem N04_prod_members (N A : ℕ) (μ : ℕ → ℕ) (f : ℕ → R) :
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

theorem localRec_classProd (fr : Frame) (ctx : Ctx) (A : ℕ) (z : List ℕ) (y : ℕ) :
    rcspTree.LocalRec (Node.mean (R := R)) (Node.classProd fr ctx A z y) := by
  show Node.mean (Node.classProd fr ctx A z y) = ∏ k ∈ Finset.range (members fr.g fr.piF A).length,
    Node.mean (Node.child (Node.classProd fr ctx A z y) k)
  have hc : ∀ k, Node.mean (Node.child (Node.classProd fr ctx A z y) k) =
      (fr.lineCG (envCtx (R := R) ctx)).F ((members fr.g fr.piF A).getD k 0)
        ((fr.lineCG (envCtx (R := R) ctx)).mview fr.piF A (getL z) y
          ((members fr.g fr.piF A).getD k 0)) := by
    intro k
    set m := (members fr.g fr.piF A).getD k 0 with hm
    have h0 : ∀ b, fr.g ≤ b → (fr.lineShape.mview fr.piF A (getL z) y m) b = 0 := fun b hb =>
      mview_eq_zero fr.lineShape fr.piF A (getL z) y m b (Or.inl hb)
    show (fr.lineCG (envCtx (R := R) ctx)).F m (getL (listOf fr.g (fr.lineShape.mview fr.piF A (getL z) y m)))
      = _
    exact congrArg ((fr.lineCG (envCtx (R := R) ctx)).F m) (getL_listOf fr.g _ h0)
  show ∏ a ∈ (Finset.range fr.g).filter (fun a => fr.piF a = A),
      (fr.lineCG (envCtx ctx)).F a ((fr.lineCG (envCtx ctx)).mview fr.piF A (getL z) y a) = _
  simp only [hc]
  exact N04_prod_members fr.g A fr.piF (fun a =>
    (fr.lineCG (envCtx ctx)).F a ((fr.lineCG (envCtx ctx)).mview fr.piF A (getL z) y a))

theorem localRec_lineSum (fr : Frame) (ctx : Ctx) (a : ℕ) (w : List ℕ) :
    rcspTree.LocalRec (Node.mean (R := R)) (Node.lineSum fr ctx a w) := by
  show Node.mean (Node.lineSum fr ctx a w) = ∑ k ∈ Finset.range (fr.lineD a a),
    Node.mean (Node.child (Node.lineSum fr ctx a w) k)
  rfl

theorem localRec_lineProd (fr : Frame) (ctx : Ctx) (a : ℕ) (w : List ℕ) (y : ℕ) :
    rcspTree.LocalRec (Node.mean (R := R)) (Node.lineProd fr ctx a w y) := by
  show Node.mean (Node.lineProd fr ctx a w y) = ∏ k ∈ Finset.range (members fr.bN fr.mu a).length,
    Node.mean (Node.child (Node.lineProd fr ctx a w y) k)
  have hc : ∀ k, Node.mean (Node.child (Node.lineProd fr ctx a w y) k) =
      (fr.baseCG (envCtx (R := R) ctx)).F ((members fr.bN fr.mu a).getD k 0)
        ((fr.baseCG (envCtx (R := R) ctx)).mview fr.mu a (getL w) y
          ((members fr.bN fr.mu a).getD k 0)) := by
    intro k
    set m := (members fr.bN fr.mu a).getD k 0 with hm
    have h0 : ∀ b, fr.bN ≤ b → (fr.baseShape.mview fr.mu a (getL w) y m) b = 0 := fun b hb =>
      mview_eq_zero fr.baseShape fr.mu a (getL w) y m b (Or.inl hb)
    show Node.mean (Node.vertexNode fr ctx m (listOf fr.bN (fr.baseShape.mview fr.mu a (getL w) y m)))
      = _
    refine (mean_vertexNode fr ctx m _).trans ?_
    exact congrArg ((fr.baseCG (envCtx (R := R) ctx)).F m) (getL_listOf fr.bN _ h0)
  show ∏ v ∈ (Finset.range fr.bN).filter (fun v => fr.mu v = a),
      (fr.baseCG (envCtx ctx)).F v ((fr.baseCG (envCtx ctx)).mview fr.mu a (getL w) y v) = _
  simp only [hc]
  exact N04_prod_members fr.bN a fr.mu (fun v =>
    (fr.baseCG (envCtx ctx)).F v ((fr.baseCG (envCtx ctx)).mview fr.mu a (getL w) y v))

theorem localRec_bfProd (y : ℕ) (ctx : Ctx) :
    rcspTree.LocalRec (Node.mean (R := R)) (Node.bfProd y ctx) := by
  cases ctx with
  | nil =>
    show Node.mean (Node.bfProd y []) = ((Node.leafVal (Node.bfProd y []) : ℤ) : R)
    simp [Node.mean, Node.leafVal]
  | cons fr ctx =>
    show _ = ∏ k ∈ Finset.range fr.K, Node.mean (Node.child (Node.bfProd y (fr :: ctx)) k)
    refine Finset.prod_congr rfl fun k _ => ?_
    have h0 : ∀ b, fr.K ≤ b → (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) y k) b = 0 := fun b hb =>
      mview_eq_zero fr.shape (fun _ => 0) 0 (fun _ => 0) y k b (Or.inl hb)
    show _ = Node.mean (Node.oracleNode (fr :: ctx) k
      (listOf fr.K (fr.shape.mview (fun _ => 0) 0 (fun _ => 0) y k)))
    rw [mean_oracleNode, getL_listOf fr.K _ h0]

end RingCSP.Alg
