module

public import RingCSP.Unif.UNodeDefs
public import RingCSP.Unif.SWidth
public import RingCSP.Alg.MixedRadix

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg

private theorem UNLeaf_scope (S : Shape) (c : Fin S.m) :
    (sdata S).scope c = (scopeList S c).map Fin.val := by
  simp [SData.scope, sdata, List.getD_eq_getElem?_getD]

private theorem UNLeaf_d (S : Shape) (x : Fin S.n) : (sdata S).d x = S.dom x := by
  simp [SData.d, sdata, List.getD_eq_getElem?_getD]

private theorem UNLeaf_scLen (S : Shape) : (sdata S).sc.length = S.m := by
  simp [sdata]

private theorem UNLeaf_bf (S : Shape) (φ c : ℕ) (hc : c < S.m) :
    QueryOK S (UNode.bfQuery (sdata S) φ c) := by
  refine ⟨hc, ?_⟩
  simp only [UNode.bfQuery]
  rw [UNLeaf_scope S ⟨c, hc⟩, List.map_map, List.forall₂_map_left_iff]
  refine List.forall₂_same.2 (fun x _ => ?_)
  simp only [Function.comp_apply, UNode.bfVal]
  have h1 : (sdata S).dom.getD x.val 1 = S.dom x := UNLeaf_d S x
  have := mrDigit_lt (sdata S).dom φ x.val (by rw [h1]; exact S.dom_pos x)
  rwa [h1] at this

private theorem UNLeaf_digits (S : Shape) (c y : ℕ) (hc : c < S.m) :
    QueryOK S (c, digitsS (sdata S) c y) := by
  refine ⟨hc, ?_⟩
  simp only [digitsS]
  rw [UNLeaf_scope S ⟨c, hc⟩, List.forall₂_iff_get]
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  have hi : i < (scopeList S ⟨c, hc⟩).length := h2
  have hg : (((scopeList S ⟨c, hc⟩).map Fin.val).map (sdata S).d).getD i 1 =
      S.dom (scopeList S ⟨c, hc⟩)[i] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp [UNLeaf_d]
  have := mrDigit_lt (((scopeList S ⟨c, hc⟩).map Fin.val).map (sdata S).d) y i
    (by rw [hg]; exact S.dom_pos _)
  rwa [hg] at this

private def UNLeaf_FrOK (sd : SData) : UFrame → Prop
  | .gen sd' _ _ => sd' = sd
  | .amp .. => True

private def UNLeaf_CtxOK (sd : SData) (ctx : UCtx) : Prop := ∀ fr ∈ ctx, UNLeaf_FrOK sd fr

private def UNLeaf_Inv (S : Shape) : UNode → Prop
  | .cst _ => True
  | .ev q => QueryOK S q
  | .bfAll sd => sd = sdata S
  | .bfAsg sd _ => sd = sdata S
  | .root _ sd => sd = sdata S
  | .znf _ ctx => UNLeaf_CtxOK (sdata S) ctx
  | .ampSum _ _ ctx => UNLeaf_CtxOK (sdata S) ctx
  | .sigma _ _ _ ctx => UNLeaf_CtxOK (sdata S) ctx
  | .bfProd _ ctx => UNLeaf_CtxOK (sdata S) ctx
  | .classSum fr ctx _ _ => UNLeaf_CtxOK (sdata S) (fr :: ctx)
  | .classProd fr ctx _ _ _ => UNLeaf_CtxOK (sdata S) (fr :: ctx)
  | .lineSum fr ctx _ _ => UNLeaf_CtxOK (sdata S) (fr :: ctx)
  | .lineProd fr ctx _ _ _ => UNLeaf_CtxOK (sdata S) (fr :: ctx)
  | .rtSumS sd c _ => sd = sdata S ∧ c < S.m

private theorem UNLeaf_oracle (S : Shape) (ctx : UCtx) (h : UNLeaf_CtxOK (sdata S) ctx)
    (A : ℕ) (z : List ℕ) : UNLeaf_Inv S (UNode.oracleNode ctx A z) := by
  cases ctx with
  | nil => simp [UNode.oracleNode, UNLeaf_Inv]
  | cons fr ctx => simpa [UNode.oracleNode, UNLeaf_Inv] using h

private theorem UNLeaf_step (c1 : ℕ) (S : Shape) (n : UNode) (hn : UNLeaf_Inv S n)
    (k : ℕ) (hk : k < (uTree c1).arity n) : UNLeaf_Inv S ((uTree c1).child n k) := by
  change k < UNode.arity n at hk
  change UNLeaf_Inv S (UNode.child c1 n k)
  cases n with
  | cst v => simp [UNode.child, UNLeaf_Inv]
  | ev q => simp [UNode.child, UNLeaf_Inv]
  | bfAll sd => simpa [UNode.child, UNLeaf_Inv] using hn
  | bfAsg sd φ =>
    simp only [UNLeaf_Inv] at hn
    subst hn
    simp only [UNode.arity, UNLeaf_scLen] at hk
    exact UNLeaf_bf S φ k hk
  | root ks sd =>
    simp only [UNLeaf_Inv] at hn
    simp [UNode.child, UNLeaf_Inv, UNLeaf_CtxOK, genFrameU, UNLeaf_FrOK, hn]
  | znf ks ctx =>
    cases ctx with
    | nil => simp [UNode.child, UNLeaf_Inv]
    | cons fr ctx =>
      simp only [UNode.child]
      split <;> exact hn
  | ampSum ks tab ctx => exact hn
  | sigma ks tab s ctx =>
    cases ctx with
    | nil => simp [UNode.child, UNLeaf_Inv]
    | cons fr ctx =>
      simp only [UNode.child, UNLeaf_Inv, UNLeaf_CtxOK] at hn ⊢
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · simp [ampFrame, UNLeaf_FrOK]
      · exact hn f hf
  | bfProd y ctx =>
    cases ctx with
    | nil => simp [UNode.child, UNLeaf_Inv]
    | cons fr ctx => exact UNLeaf_oracle S _ hn _ _
  | classSum fr ctx A z => exact hn
  | classProd fr ctx A z y => exact hn
  | lineSum fr ctx a w => exact hn
  | lineProd fr ctx a w y =>
    simp only [UNode.child]
    simp only [UNode.arity] at hk
    have hm : (members fr.bN fr.mu a).getD k 0 < fr.bN := by
      rw [List.getD_eq_getElem _ _ hk]
      have := List.getElem_mem hk
      simp only [members, List.mem_filter, List.mem_range] at this
      exact this.1
    have hfr : UNLeaf_FrOK (sdata S) fr := hn fr List.mem_cons_self
    have hctx : UNLeaf_CtxOK (sdata S) ctx := fun f hf => hn f (List.mem_cons_of_mem _ hf)
    generalize (members fr.bN fr.mu a).getD k 0 = v at hm ⊢
    cases fr with
    | gen sd K pi =>
      simp only [UNLeaf_FrOK] at hfr
      subst hfr
      simp only [UFrame.bN, UNLeaf_scLen] at hm
      simp [UNode.vertexNode, UNLeaf_Inv, hm]
    | amp T s tab K pi =>
      simp only [UNode.vertexNode]
      split
      · exact UNLeaf_oracle S _ hctx _ _
      · split <;> simp [UNLeaf_Inv]
  | rtSumS sd c w =>
    simp only [UNLeaf_Inv] at hn
    obtain ⟨rfl, hc⟩ := hn
    simp only [UNode.child]
    split
    · exact UNLeaf_digits S c k hc
    · simp [UNLeaf_Inv]

/-- **N16.** -/
theorem queryOK_of_reach (c1 x0 : ℕ) (S : Shape) (hS : S.Reduced) (n : UNode)
    (hn : (uTree c1).Reach (top x0 (sdata S)) n) (hk : (uTree c1).kind n = .eval) :
    QueryOK S ((uTree c1).ev n) := by
  have hinv : UNLeaf_Inv S n := by
    clear hk
    induction hn with
    | refl =>
      unfold top
      split <;> simp [UNLeaf_Inv]
    | step k _ _ hk ih => exact UNLeaf_step c1 S _ ih k hk
  cases n with
  | ev q => exact hinv
  | _ => simp [uTree, UNode.kind] at hk <;> (try split at hk) <;> simp_all

end RingCSP.Unif
