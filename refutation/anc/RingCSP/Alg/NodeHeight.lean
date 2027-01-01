module

public import RingCSP.Alg.NodeDefs
public import RingCSP.Alg.TreeSem

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front

private theorem NodeHeight_kseq_pos (j : ℕ) : 0 < Kseq j := by
  induction j with
  | zero => simp [Kseq]
  | succ j ih => simp only [Kseq]; exact pow_pos ih _

private theorem NodeHeight_ksOf_eq (j : ℕ) :
    ksOf j = Kseq j :: (List.range j).reverse.map Kseq := by
  simp [ksOf, List.range_succ]

private theorem NodeHeight_oracle_le (ctx : Ctx) (A : ℕ) (z : List ℕ) :
    (Node.oracleNode ctx A z).height ≤ 5 * ctx.length := by
  cases ctx with
  | nil => simp [Node.oracleNode, Node.height]
  | cons fr ctx' => simp [Node.oracleNode, Node.height] <;> omega

private theorem NodeHeight_vertex_lt (fr : Frame) (ctx : Ctx) (v : ℕ) (w : List ℕ) :
    (Node.vertexNode fr ctx v w).height < 5 * ctx.length + 2 := by
  cases fr with
  | gen G K pi => simp [Node.vertexNode, Node.height] <;> omega
  | amp T s K pi =>
    simp only [Node.vertexNode]
    split_ifs with h1 h2
    · exact lt_of_le_of_lt (NodeHeight_oracle_le _ _ _) (by omega)
    · simp [Node.height] <;> omega
    · simp [Node.height] <;> omega

theorem heightOK_all (n : Node) : rcspTree.HeightOK n := by
  unfold TreeSpec.HeightOK
  cases n with
  | leaf v => simp [rcspTree, Node.kind]
  | root ks G =>
    cases ks with
    | nil => simp [rcspTree, Node.kind, rootOK]
    | cons K ks' =>
      by_cases hK : 1 ≤ K
      · have hkind : rcspTree.kind (Node.root (K :: ks') G) = Kind.choose := by
          simp [rcspTree, Node.kind, rootOK, hK]
        rw [hkind]
        refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun _ => ?_⟩
        · simp [rcspTree, Node.height] <;> omega
        · simp [rcspTree, Node.height, Node.child] <;> omega
        · show 0 < K ^ (K ^ 6)
          exact pow_pos (by omega) _
      · have hkind : rcspTree.kind (Node.root (K :: ks') G) = Kind.leaf := by
          simp [rcspTree, Node.kind, rootOK, hK]
        rw [hkind]
        simp
  | znf ks ctx =>
    cases ctx with
    | nil => simp [rcspTree, Node.kind]
    | cons fr ctx' =>
      have hkind : rcspTree.kind (Node.znf ks (fr :: ctx')) = Kind.sum := by
        simp [rcspTree, Node.kind]
      rw [hkind]
      refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
      · simp [rcspTree, Node.height] <;> omega
      · simp only [rcspTree, Node.child]
        split <;> simp [rcspTree, Node.height] <;> omega
  | sigma ks s ctx =>
    cases ctx with
    | nil => simp [rcspTree, Node.kind, sigOK]
    | cons fr ctx' =>
      cases ks with
      | nil => simp [rcspTree, Node.kind, sigOK]
      | cons K' ks' =>
        by_cases hK : 1 ≤ K'
        · have hkind : rcspTree.kind (Node.sigma (K' :: ks') s (fr :: ctx')) = Kind.choose := by
            simp [rcspTree, Node.kind, sigOK, hK]
          rw [hkind]
          refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun _ => ?_⟩
          · simp [rcspTree, Node.height] <;> omega
          · simp [rcspTree, Node.height, Node.child] <;> omega
          · show 0 < K' ^ (K' ^ 6)
            exact pow_pos (by omega) _
        · have hkind : rcspTree.kind (Node.sigma (K' :: ks') s (fr :: ctx')) = Kind.leaf := by
            simp [rcspTree, Node.kind, sigOK, hK]
          rw [hkind]
          simp
  | bfProd y ctx =>
    cases ctx with
    | nil => simp [rcspTree, Node.kind]
    | cons fr ctx' =>
      have hkind : rcspTree.kind (Node.bfProd y (fr :: ctx')) = Kind.prod := by
        simp [rcspTree, Node.kind]
      rw [hkind]
      refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
      · simp [rcspTree, Node.height] <;> omega
      · simp only [rcspTree, Node.child]
        refine lt_of_le_of_lt (NodeHeight_oracle_le _ _ _) ?_
        simp [rcspTree, Node.height] <;> omega
  | classSum fr ctx A z =>
    have hkind : rcspTree.kind (Node.classSum fr ctx A z) = Kind.sum := by
      simp [rcspTree, Node.kind]
    rw [hkind]
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
    · simp [rcspTree, Node.height] <;> omega
    · simp [rcspTree, Node.height, Node.child] <;> omega
  | classProd fr ctx A z y =>
    have hkind : rcspTree.kind (Node.classProd fr ctx A z y) = Kind.prod := by
      simp [rcspTree, Node.kind]
    rw [hkind]
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
    · simp [rcspTree, Node.height] <;> omega
    · simp [rcspTree, Node.height, Node.child] <;> omega
  | lineSum fr ctx a w =>
    have hkind : rcspTree.kind (Node.lineSum fr ctx a w) = Kind.sum := by
      simp [rcspTree, Node.kind]
    rw [hkind]
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
    · simp [rcspTree, Node.height] <;> omega
    · simp [rcspTree, Node.height, Node.child] <;> omega
  | lineProd fr ctx a w y =>
    have hkind : rcspTree.kind (Node.lineProd fr ctx a w y) = Kind.prod := by
      simp [rcspTree, Node.kind]
    rw [hkind]
    refine ⟨fun _ => ⟨?_, fun i _ => ?_⟩, fun h => by simp at h⟩
    · simp [rcspTree, Node.height] <;> omega
    · simp only [rcspTree, Node.child]
      refine lt_of_lt_of_le (NodeHeight_vertex_lt _ _ _ _) ?_
      simp [rcspTree, Node.height] <;> omega
  | rtSum G c w =>
    have hkind : rcspTree.kind (Node.rtSum G c w) = Kind.sum := by
      simp [rcspTree, Node.kind]
    rw [hkind]
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
    · simp [rcspTree, Node.height] <;> omega
    · simp [rcspTree, Node.height, Node.child] <;> omega

theorem height_rootJ (G : RCNF) (j : ℕ) : rcspTree.height (rootJ G j) = 7 * j + 9 := by
  simp [rcspTree, rootJ, Node.height, ksOf] <;> omega

theorem reach_height_le (root n : Node) (h : rcspTree.Reach root n) :
    rcspTree.height n ≤ rcspTree.height root := by
  induction h with
  | refl => exact le_refl _
  | @step n k hn hk hlt ih =>
    have hH := heightOK_all n
    unfold TreeSpec.HeightOK at hH
    have h2 := (hH.1 hk).2 k hlt
    exact le_of_lt (lt_of_lt_of_le h2 ih)

theorem rootOK_ksOf (j : ℕ) : rootOK (ksOf j) = true := by
  have hpos : 1 ≤ Kseq j := NodeHeight_kseq_pos j
  rw [NodeHeight_ksOf_eq j]
  simp [rootOK, hpos]

theorem arity_root_pos (G : RCNF) (j : ℕ) :
    rcspTree.kind (rootJ G j) = Kind.choose ∧ 0 < rcspTree.arity (rootJ G j) := by
  refine ⟨?_, ?_⟩
  · simp [rcspTree, rootJ, Node.kind, rootOK_ksOf j]
  · simp only [rcspTree, rootJ, Node.arity, NodeHeight_ksOf_eq j, List.headD_cons]
    exact pow_pos (NodeHeight_kseq_pos j) _

end RingCSP.Alg
