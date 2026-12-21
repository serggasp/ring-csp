module

public import RingCSP.UnifSeg.SNodeDefs
public import RingCSP.Unif.UNHeight
public import RingCSP.Unif.UNLeaf

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif RingCSPSpecUniform

/-! ### Heights -/

private theorem SNReach_oracle_le (ctx : SCtx) (A : ℕ) (z : List ℕ) :
    (SNode.oracleNode ctx A z).height ≤ 5 * ctx.length := by
  cases ctx with
  | nil => simp [SNode.oracleNode, SNode.height]
  | cons fr ctx' => simp [SNode.oracleNode, SNode.height] <;> omega

private theorem SNReach_vertex_lt (fr : SFrame) (ctx : SCtx) (v : ℕ) (w : List ℕ) :
    (SNode.vertexNode fr ctx v w).height < 5 * ctx.length + 2 := by
  cases fr with
  | gen sd K pi => simp [SNode.vertexNode, SNode.height] <;> omega
  | amp T s st K pi =>
    simp only [SNode.vertexNode]
    split_ifs with h1 h2
    · exact lt_of_le_of_lt (SNReach_oracle_le _ _ _) (by omega)
    · simp [SNode.height] <;> omega
    · simp [SNode.height] <;> omega

/-- **N06 (heights).** Every node satisfies `HeightOK`. -/
theorem uTreeS_heightOK (c1 cp : ℕ) (n : SNode) : (uTreeS c1 cp).HeightOK n := by
  unfold UTree.HeightOK
  cases n with
  | cst v => simp [UTree.IsLeaf, uTreeS, SNode.kind]
  | ev q => simp [UTree.IsLeaf, uTreeS, SNode.kind]
  | bfAll sd =>
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp [uTreeS, SNode.kind] at h⟩
    · simp [uTreeS, SNode.height]
    · simp [uTreeS, SNode.height, SNode.child]
  | bfAsg sd φ =>
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp [uTreeS, SNode.kind] at h⟩
    · simp [uTreeS, SNode.height]
    · simp [uTreeS, SNode.height, SNode.child]
  | root ks pad sd =>
    cases ks with
    | nil => simp [UTree.IsLeaf, uTreeS, SNode.kind, rootOKS]
    | cons p ks' =>
      obtain ⟨K, g, l⟩ := p
      by_cases hK1 : 1 ≤ K
      · have hk : (uTreeS c1 cp).kind (SNode.root ((K, g, l) :: ks') pad sd) = .choose := by
          simp [uTreeS, SNode.kind, rootOKS, hK1]
        simp only [UTree.IsLeaf, hk]
        refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun _ => ?_⟩
        · simp [uTreeS, SNode.height] <;> omega
        · simp [uTreeS, SNode.height, SNode.child] <;> omega
        · have h1 : 0 < hK ((K, g, l) :: ks') := by simp [hK]; omega
          simp only [uTreeS, SNode.arity]
          exact pow_pos h1 _
      · have hk : (uTreeS c1 cp).kind (SNode.root ((K, g, l) :: ks') pad sd) = .const := by
          simp [uTreeS, SNode.kind, rootOKS, hK1]
        simp [UTree.IsLeaf, hk]
  | znf ks pad ctx =>
    cases ctx with
    | nil => simp [UTree.IsLeaf, uTreeS, SNode.kind]
    | cons fr ctx' =>
      have hk : (uTreeS c1 cp).kind (SNode.znf ks pad (fr :: ctx')) = .sum := by
        simp [uTreeS, SNode.kind]
      simp only [UTree.IsLeaf, hk]
      refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
      · simp [uTreeS, SNode.height] <;> omega
      · simp only [uTreeS, SNode.child]
        split
        · simp [uTreeS, SNode.height] <;> omega
        · simp [uTreeS, SNode.height] <;> omega
  | ampSum ks pad st ctx =>
    cases ctx with
    | nil => simp [UTree.IsLeaf, uTreeS, SNode.kind]
    | cons fr ctx' =>
      have hk : (uTreeS c1 cp).kind (SNode.ampSum ks pad st (fr :: ctx')) = .sum := by
        simp [uTreeS, SNode.kind]
      simp only [UTree.IsLeaf, hk]
      refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
      · simp [uTreeS, SNode.height] <;> omega
      · simp [uTreeS, SNode.height, SNode.child] <;> omega
  | sigma ks pad st s ctx =>
    cases ctx with
    | nil => simp [UTree.IsLeaf, uTreeS, SNode.kind, sigOKS]
    | cons fr ctx' =>
      cases ks with
      | nil => simp [UTree.IsLeaf, uTreeS, SNode.kind, sigOKS]
      | cons p ks' =>
        obtain ⟨K', g', l'⟩ := p
        by_cases hK1 : 1 ≤ K'
        · have hk : (uTreeS c1 cp).kind
              (SNode.sigma ((K', g', l') :: ks') pad st s (fr :: ctx')) = .choose := by
            simp [uTreeS, SNode.kind, sigOKS, hK1]
          simp only [UTree.IsLeaf, hk]
          refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun _ => ?_⟩
          · simp [uTreeS, SNode.height] <;> omega
          · simp [uTreeS, SNode.height, SNode.child] <;> omega
          · have h1 : 0 < hK ((K', g', l') :: ks') := by simp [hK]; omega
            simp only [uTreeS, SNode.arity]
            exact pow_pos h1 _
        · have hk : (uTreeS c1 cp).kind
              (SNode.sigma ((K', g', l') :: ks') pad st s (fr :: ctx')) = .const := by
            simp [uTreeS, SNode.kind, sigOKS, hK1]
          simp [UTree.IsLeaf, hk]
  | bfProd y ctx =>
    cases ctx with
    | nil => simp [UTree.IsLeaf, uTreeS, SNode.kind]
    | cons fr ctx' =>
      have hk : (uTreeS c1 cp).kind (SNode.bfProd y (fr :: ctx')) = .prod := by
        simp [uTreeS, SNode.kind]
      simp only [UTree.IsLeaf, hk]
      refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
      · simp [uTreeS, SNode.height] <;> omega
      · simp only [uTreeS, SNode.child]
        refine lt_of_le_of_lt (SNReach_oracle_le _ _ _) ?_
        simp [uTreeS, SNode.height] <;> omega
  | classSum fr ctx A z =>
    have hk : (uTreeS c1 cp).kind (SNode.classSum fr ctx A z) = .sum := by
      simp [uTreeS, SNode.kind]
    simp only [UTree.IsLeaf, hk]
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
    · simp [uTreeS, SNode.height] <;> omega
    · simp [uTreeS, SNode.height, SNode.child] <;> omega
  | classProd fr ctx A z y =>
    have hk : (uTreeS c1 cp).kind (SNode.classProd fr ctx A z y) = .prod := by
      simp [uTreeS, SNode.kind]
    simp only [UTree.IsLeaf, hk]
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
    · simp [uTreeS, SNode.height] <;> omega
    · simp [uTreeS, SNode.height, SNode.child] <;> omega
  | lineSum fr ctx a w =>
    have hk : (uTreeS c1 cp).kind (SNode.lineSum fr ctx a w) = .sum := by
      simp [uTreeS, SNode.kind]
    simp only [UTree.IsLeaf, hk]
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
    · simp [uTreeS, SNode.height] <;> omega
    · simp [uTreeS, SNode.height, SNode.child] <;> omega
  | lineProd fr ctx a w y =>
    have hk : (uTreeS c1 cp).kind (SNode.lineProd fr ctx a w y) = .prod := by
      simp [uTreeS, SNode.kind]
    simp only [UTree.IsLeaf, hk]
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
    · simp [uTreeS, SNode.height] <;> omega
    · simp only [uTreeS, SNode.child]
      exact lt_of_lt_of_le (SNReach_vertex_lt _ _ _ _) (by simp [SNode.height])
  | rtSumS sd c w =>
    have hk : (uTreeS c1 cp).kind (SNode.rtSumS sd c w) = .sum := by
      simp [uTreeS, SNode.kind]
    simp only [UTree.IsLeaf, hk]
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
    · simp [uTreeS, SNode.height]
    · simp only [uTreeS, SNode.child]
      split <;> simp [uTreeS, SNode.height]

/-! ### Level lists and the pad invariant -/

private theorem SNReach_ksS_succ (x0 i : ℕ) :
    ksS x0 (i + 1) = (Khat x0 (i + 1), ghat x0 (i + 1), lam0 x0 (i + 1)) :: ksS x0 i := by
  simp [ksS, List.range_succ]

private theorem SNReach_ksS_zero (x0 : ℕ) :
    ksS x0 0 = [(Khat x0 0, ghat x0 0, lam0 x0 0)] := by
  simp [ksS]

private theorem SNReach_hL0 (x0 i : ℕ) : hL0 (ksS x0 i) = lam0 x0 i := by
  cases i with
  | zero => rw [SNReach_ksS_zero]; simp [hL0]
  | succ i => rw [SNReach_ksS_succ]; simp [hL0]

/-- The tail of a level list is shorter in index: `ksS x0 i` for `i ≤ j`, its tail is `[]` or
`ksS x0 i'` with `i' < j`. -/
private theorem SNReach_tail (x0 i j : ℕ) (h : i ≤ j) :
    (ksS x0 i).tail = [] ∨ ∃ i' < j, (ksS x0 i).tail = ksS x0 i' := by
  cases i with
  | zero => left; rw [SNReach_ksS_zero]; rfl
  | succ i' =>
    right
    exact ⟨i', by omega, by rw [SNReach_ksS_succ, List.tail_cons]⟩

/-- The level list and pad of a `znf`, `ampSum` or `sigma` node: the pad is `padTop x0 cp j` for
some `j`, and the levels are empty or `ksS x0 i` with `i < j`. -/
private def SNReach_ok (x0 cp : ℕ) (ks : List SLevel) (pad : List Unit) : Prop :=
  ∃ j, pad = padTop x0 cp j ∧ (ks = [] ∨ ∃ i < j, ks = ksS x0 i)

/-- The invariant of the nodes reachable from the top (only the pad-carrying nodes constrain). -/
private def SNReach_Inv (x0 cp : ℕ) : SNode → Prop
  | .root ks pad _ => ∃ j, ks = ksS x0 j ∧ pad = padTop x0 cp j
  | .znf ks pad _ => SNReach_ok x0 cp ks pad
  | .ampSum ks pad _ _ => SNReach_ok x0 cp ks pad
  | .sigma ks pad _ _ _ => SNReach_ok x0 cp ks pad
  | _ => True

private theorem SNReach_oracle_inv (x0 cp : ℕ) (ctx : SCtx) (A : ℕ) (z : List ℕ) :
    SNReach_Inv x0 cp (SNode.oracleNode ctx A z) := by
  cases ctx with
  | nil => simp [SNode.oracleNode, SNReach_Inv]
  | cons fr ctx' => simp [SNode.oracleNode, SNReach_Inv]

private theorem SNReach_vertex_inv (x0 cp : ℕ) (fr : SFrame) (ctx : SCtx) (v : ℕ) (w : List ℕ) :
    SNReach_Inv x0 cp (SNode.vertexNode fr ctx v w) := by
  cases fr with
  | gen sd K pi => simp [SNode.vertexNode, SNReach_Inv]
  | amp T s st K pi =>
    simp only [SNode.vertexNode]
    split
    · exact SNReach_oracle_inv _ _ _ _ _
    · split <;> simp [SNReach_Inv]

private theorem SNReach_child (c1 cp x0 : ℕ) (n : SNode) (hn : SNReach_Inv x0 cp n) (k : ℕ) :
    SNReach_Inv x0 cp (SNode.child c1 cp n k) := by
  cases n with
  | cst v => simp [SNode.child, SNReach_Inv]
  | ev q => simp [SNode.child, SNReach_Inv]
  | bfAll sd => simp [SNode.child, SNReach_Inv]
  | bfAsg sd φ => simp [SNode.child, SNReach_Inv]
  | root ks pad sd =>
    obtain ⟨j, rfl, rfl⟩ := hn
    simp only [SNode.child, SNReach_Inv, SNReach_ok]
    rcases SNReach_tail x0 j j le_rfl with h | ⟨i, hi, h⟩
    · exact ⟨j, rfl, Or.inl h⟩
    · exact ⟨j, rfl, Or.inr ⟨i, hi, h⟩⟩
  | znf ks pad ctx =>
    simp only [SNReach_Inv] at hn
    cases ctx with
    | nil => simp [SNode.child, SNReach_Inv]
    | cons fr ctx' =>
      simp only [SNode.child]
      split
      · simp only [SNReach_Inv]
        exact hn
      · simp [SNReach_Inv]
  | ampSum ks pad st ctx =>
    simp only [SNReach_Inv] at hn
    simp only [SNode.child, SNReach_Inv]
    exact hn
  | sigma ks pad st s ctx =>
    simp only [SNReach_Inv, SNReach_ok] at hn
    cases ctx with
    | nil => simp [SNode.child, SNReach_Inv]
    | cons fr ctx' =>
      obtain ⟨j, rfl, hks⟩ := hn
      simp only [SNode.child, SNReach_Inv, SNReach_ok]
      rcases hks with h | ⟨i, hi, h⟩
      · subst h
        exact ⟨j, rfl, Or.inl rfl⟩
      · subst h
        rcases SNReach_tail x0 i j hi.le with h' | ⟨i', hi', h'⟩
        · exact ⟨j, rfl, Or.inl h'⟩
        · exact ⟨j, rfl, Or.inr ⟨i', hi', h'⟩⟩
  | bfProd y ctx =>
    cases ctx with
    | nil => simp [SNode.child, SNReach_Inv]
    | cons fr ctx' => simp [SNode.child, SNode.oracleNode, SNReach_Inv]
  | classSum fr ctx A z => simp [SNode.child, SNReach_Inv]
  | classProd fr ctx A z y => simp [SNode.child, SNReach_Inv]
  | lineSum fr ctx a w => simp [SNode.child, SNReach_Inv]
  | lineProd fr ctx a w y =>
    simp only [SNode.child]
    exact SNReach_vertex_inv _ _ _ _ _ _
  | rtSumS sd c w =>
    simp only [SNode.child]
    split <;> simp [SNReach_Inv]

private theorem SNReach_inv (c1 cp x0 : ℕ) (sd : SData) (n : SNode)
    (hn : (uTreeS c1 cp).Reach (topS x0 cp sd) n) : SNReach_Inv x0 cp n := by
  induction hn with
  | refl =>
    unfold topS
    split
    · simp [SNReach_Inv]
    · simp only [SNReach_Inv]
      exact ⟨_, rfl, rfl⟩
  | step k _ _ _ ih => exact SNReach_child c1 cp x0 _ ih k

/-- **N06 (pad).** Every reachable `znf` node with a level list has a pad long enough for its tables. -/
theorem reach_pad (c1 cp x0 : ℕ) (sd : SData) (n : SNode)
    (hn : (uTreeS c1 cp).Reach (topS x0 cp sd) n) :
    ∀ ks pad ctx, n = .znf ks pad ctx → ks ≠ [] → 1 ≤ hL0 ks ∧ 2 ^ (cp * hL0 ks) ≤ pad.length := by
  intro ks pad ctx hnz hks
  have hI := SNReach_inv c1 cp x0 sd n hn
  subst hnz
  simp only [SNReach_Inv, SNReach_ok] at hI
  obtain ⟨j, rfl, hk⟩ := hI
  rcases hk with h | ⟨i, hi, h⟩
  · exact absurd h hks
  · subst h
    rw [SNReach_hL0, padTop, List.length_replicate]
    have hl : lam0 x0 i ≤ lam0 x0 (j - 1) := by
      unfold lam0
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨?_, ?_⟩
    · unfold lam0
      exact Nat.one_le_two_pow
    · exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left cp hl)

/-! ### Valid queries on the reachable `eval` nodes -/

private theorem SNReach_scope (S : Shape) (c : Fin S.m) :
    (sdata S).scope c = (scopeList S c).map Fin.val := by
  simp [SData.scope, sdata, List.getD_eq_getElem?_getD]

private theorem SNReach_d (S : Shape) (x : Fin S.n) : (sdata S).d x = S.dom x := by
  simp [SData.d, sdata, List.getD_eq_getElem?_getD]

private theorem SNReach_scLen (S : Shape) : (sdata S).sc.length = S.m := by
  simp [sdata]

private theorem SNReach_bf (S : Shape) (φ c : ℕ) (hc : c < S.m) :
    QueryOK S (SNode.bfQuery (sdata S) φ c) := by
  refine ⟨hc, ?_⟩
  simp only [SNode.bfQuery]
  rw [SNReach_scope S ⟨c, hc⟩, List.map_map, List.forall₂_map_left_iff]
  refine List.forall₂_same.2 (fun x _ => ?_)
  simp only [Function.comp_apply, SNode.bfVal]
  have h1 : (sdata S).dom.getD x.val 1 = S.dom x := SNReach_d S x
  have := mrDigit_lt (sdata S).dom φ x.val (by rw [h1]; exact S.dom_pos x)
  rwa [h1] at this

private theorem SNReach_digits (S : Shape) (c y : ℕ) (hc : c < S.m) :
    QueryOK S (c, digitsS (sdata S) c y) := by
  refine ⟨hc, ?_⟩
  simp only [digitsS]
  rw [SNReach_scope S ⟨c, hc⟩, List.forall₂_iff_get]
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  have hi : i < (scopeList S ⟨c, hc⟩).length := h2
  have hg : (((scopeList S ⟨c, hc⟩).map Fin.val).map (sdata S).d).getD i 1 =
      S.dom (scopeList S ⟨c, hc⟩)[i] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp [SNReach_d]
  have := mrDigit_lt (((scopeList S ⟨c, hc⟩).map Fin.val).map (sdata S).d) y i
    (by rw [hg]; exact S.dom_pos _)
  rwa [hg] at this

private def SNReach_FrOK (sd : SData) : SFrame → Prop
  | .gen sd' _ _ => sd' = sd
  | .amp .. => True

private def SNReach_CtxOK (sd : SData) (ctx : SCtx) : Prop := ∀ fr ∈ ctx, SNReach_FrOK sd fr

private def SNReach_QInv (S : Shape) : SNode → Prop
  | .cst _ => True
  | .ev q => QueryOK S q
  | .bfAll sd => sd = sdata S
  | .bfAsg sd _ => sd = sdata S
  | .root _ _ sd => sd = sdata S
  | .znf _ _ ctx => SNReach_CtxOK (sdata S) ctx
  | .ampSum _ _ _ ctx => SNReach_CtxOK (sdata S) ctx
  | .sigma _ _ _ _ ctx => SNReach_CtxOK (sdata S) ctx
  | .bfProd _ ctx => SNReach_CtxOK (sdata S) ctx
  | .classSum fr ctx _ _ => SNReach_CtxOK (sdata S) (fr :: ctx)
  | .classProd fr ctx _ _ _ => SNReach_CtxOK (sdata S) (fr :: ctx)
  | .lineSum fr ctx _ _ => SNReach_CtxOK (sdata S) (fr :: ctx)
  | .lineProd fr ctx _ _ _ => SNReach_CtxOK (sdata S) (fr :: ctx)
  | .rtSumS sd c _ => sd = sdata S ∧ c < S.m

private theorem SNReach_oracle (S : Shape) (ctx : SCtx) (h : SNReach_CtxOK (sdata S) ctx)
    (A : ℕ) (z : List ℕ) : SNReach_QInv S (SNode.oracleNode ctx A z) := by
  cases ctx with
  | nil => simp [SNode.oracleNode, SNReach_QInv]
  | cons fr ctx => simpa [SNode.oracleNode, SNReach_QInv] using h

private theorem SNReach_QStep (c1 cp : ℕ) (S : Shape) (n : SNode) (hn : SNReach_QInv S n)
    (k : ℕ) (hk : k < SNode.arity n) : SNReach_QInv S (SNode.child c1 cp n k) := by
  cases n with
  | cst v => simp [SNode.child, SNReach_QInv]
  | ev q => simp [SNode.child, SNReach_QInv]
  | bfAll sd =>
    simpa [SNode.child, SNReach_QInv] using hn
  | bfAsg sd φ =>
    simp only [SNReach_QInv] at hn
    subst hn
    simp only [SNode.arity, SNReach_scLen] at hk
    exact SNReach_bf S φ k hk
  | root ks pad sd =>
    simp only [SNReach_QInv] at hn
    simp [SNode.child, SNReach_QInv, SNReach_CtxOK, genFrameS, SNReach_FrOK, hn]
  | znf ks pad ctx =>
    cases ctx with
    | nil => simp [SNode.child, SNReach_QInv]
    | cons fr ctx' =>
      simp only [SNReach_QInv] at hn
      simp only [SNode.child]
      split <;> exact hn
  | ampSum ks pad st ctx => exact hn
  | sigma ks pad st s ctx =>
    cases ctx with
    | nil => simp [SNode.child, SNReach_QInv]
    | cons fr ctx' =>
      simp only [SNode.child, SNReach_QInv, SNReach_CtxOK] at hn ⊢
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · simp [ampFrameS, SNReach_FrOK]
      · exact hn f hf
  | bfProd y ctx =>
    cases ctx with
    | nil => simp [SNode.child, SNReach_QInv]
    | cons fr ctx' => exact SNReach_oracle S _ hn _ _
  | classSum fr ctx A z => exact hn
  | classProd fr ctx A z y => exact hn
  | lineSum fr ctx a w => exact hn
  | lineProd fr ctx a w y =>
    simp only [SNode.child]
    simp only [SNode.arity] at hk
    have hm : (members fr.bN fr.mu a).getD k 0 < fr.bN := by
      rw [List.getD_eq_getElem _ _ hk]
      have := List.getElem_mem hk
      simp only [members, List.mem_filter, List.mem_range] at this
      exact this.1
    simp only [SNReach_QInv] at hn
    have hfr : SNReach_FrOK (sdata S) fr := hn fr List.mem_cons_self
    have hctx : SNReach_CtxOK (sdata S) ctx := fun f hf => hn f (List.mem_cons_of_mem _ hf)
    generalize (members fr.bN fr.mu a).getD k 0 = v at hm ⊢
    cases fr with
    | gen sd K pi =>
      simp only [SNReach_FrOK] at hfr
      subst hfr
      simp only [SFrame.bN, SNReach_scLen] at hm
      simp [SNode.vertexNode, SNReach_QInv, hm]
    | amp T s tab K pi =>
      simp only [SNode.vertexNode]
      split
      · exact SNReach_oracle S _ hctx _ _
      · split <;> simp [SNReach_QInv]
  | rtSumS sd c w =>
    simp only [SNReach_QInv] at hn
    obtain ⟨rfl, hc⟩ := hn
    simp only [SNode.child]
    split
    · exact SNReach_digits S c k hc
    · simp [SNReach_QInv]

private theorem SNReach_QInv_reach (c1 cp x0 : ℕ) (S : Shape) (n : SNode)
    (hn : (uTreeS c1 cp).Reach (topS x0 cp (sdata S)) n) : SNReach_QInv S n := by
  induction hn with
  | refl =>
    unfold topS
    split
    · simp [SNReach_QInv]
    · simp [SNReach_QInv]
  | step k _ _ hk ih => exact SNReach_QStep c1 cp S _ ih k hk

/-- **N06 (queries).** Every reachable `eval` node asks a valid query. -/
theorem queryOKS_of_reach (c1 cp x0 : ℕ) (S : Shape) (hS : S.Reduced) (n : SNode)
    (hn : (uTreeS c1 cp).Reach (topS x0 cp (sdata S)) n) (hk : (uTreeS c1 cp).kind n = .eval) :
    QueryOK S ((uTreeS c1 cp).ev n) := by
  have hinv := SNReach_QInv_reach c1 cp x0 S n hn
  cases n with
  | ev q => exact hinv
  | _ => simp [uTreeS, SNode.kind] at hk <;> (try split at hk) <;> simp_all

end RingCSP.UnifSeg
