module

public import RingCSP.Unif.UNodeDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

/-- The height of a `oracleNode` is at most `5 · |ctx|`. -/
private theorem UNHeight_oracle_le (ctx : UCtx) (A : ℕ) (z : List ℕ) :
    (UNode.oracleNode ctx A z).height ≤ 5 * ctx.length := by
  cases ctx with
  | nil => simp [UNode.oracleNode, UNode.height]
  | cons fr ctx' => simp [UNode.oracleNode, UNode.height] <;> omega

/-- The height of a `vertexNode` is below `5 · |ctx| + 2`. -/
private theorem UNHeight_vertex_lt (fr : UFrame) (ctx : UCtx) (v : ℕ) (w : List ℕ) :
    (UNode.vertexNode fr ctx v w).height < 5 * ctx.length + 2 := by
  cases fr with
  | gen sd K pi => simp [UNode.vertexNode, UNode.height] <;> omega
  | amp T s tab K pi =>
    simp only [UNode.vertexNode]
    split_ifs with h1 h2
    · exact lt_of_le_of_lt (UNHeight_oracle_le _ _ _) (by omega)
    · simp [UNode.height] <;> omega
    · simp [UNode.height] <;> omega

/-- **N04.** Every node satisfies `HeightOK`. -/
theorem uTree_heightOK (c1 : ℕ) (n : UNode) : (uTree c1).HeightOK n := by
  unfold UTree.HeightOK
  cases n with
  | cst v => simp [UTree.IsLeaf, uTree, UNode.kind]
  | ev q => simp [UTree.IsLeaf, uTree, UNode.kind]
  | bfAll sd =>
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp [uTree, UNode.kind] at h⟩
    · simp [uTree, UNode.height]
    · simp [uTree, UNode.height, UNode.child]
  | bfAsg sd φ =>
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp [uTree, UNode.kind] at h⟩
    · simp [uTree, UNode.height]
    · simp [uTree, UNode.height, UNode.child]
  | root ks sd =>
    cases ks with
    | nil => simp [UTree.IsLeaf, uTree, UNode.kind, rootOKU]
    | cons p ks' =>
      obtain ⟨K, g⟩ := p
      by_cases hK : 1 ≤ K
      · have hk : (uTree c1).kind (UNode.root ((K, g) :: ks') sd) = .choose := by
          simp [uTree, UNode.kind, rootOKU, hK]
        simp only [UTree.IsLeaf, hk]
        refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun _ => ?_⟩
        · simp [uTree, UNode.height] <;> omega
        · simp [uTree, UNode.height, UNode.child] <;> omega
        · simp only [uTree, UNode.arity, List.headD_cons]
          exact pow_pos (by omega) _
      · have hk : (uTree c1).kind (UNode.root ((K, g) :: ks') sd) = .const := by
          simp [uTree, UNode.kind, rootOKU, hK]
        simp [UTree.IsLeaf, hk]
  | znf ks ctx =>
    cases ctx with
    | nil => simp [UTree.IsLeaf, uTree, UNode.kind]
    | cons fr ctx' =>
      have hk : (uTree c1).kind (UNode.znf ks (fr :: ctx')) = .sum := by
        simp [uTree, UNode.kind]
      simp only [UTree.IsLeaf, hk]
      refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
      · simp [uTree, UNode.height] <;> omega
      · simp only [uTree, UNode.child]
        split
        · simp [uTree, UNode.height] <;> omega
        · simp [uTree, UNode.height] <;> omega
  | ampSum ks tab ctx =>
    cases ctx with
    | nil => simp [UTree.IsLeaf, uTree, UNode.kind]
    | cons fr ctx' =>
      have hk : (uTree c1).kind (UNode.ampSum ks tab (fr :: ctx')) = .sum := by
        simp [uTree, UNode.kind]
      simp only [UTree.IsLeaf, hk]
      refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
      · simp [uTree, UNode.height] <;> omega
      · simp [uTree, UNode.height, UNode.child] <;> omega
  | sigma ks tab s ctx =>
    cases ctx with
    | nil => simp [UTree.IsLeaf, uTree, UNode.kind, sigOKU]
    | cons fr ctx' =>
      cases ks with
      | nil => simp [UTree.IsLeaf, uTree, UNode.kind, sigOKU]
      | cons p ks' =>
        obtain ⟨K', g'⟩ := p
        by_cases hK : 1 ≤ K'
        · have hk : (uTree c1).kind (UNode.sigma ((K', g') :: ks') tab s (fr :: ctx')) = .choose := by
            simp [uTree, UNode.kind, sigOKU, hK]
          simp only [UTree.IsLeaf, hk]
          refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun _ => ?_⟩
          · simp [uTree, UNode.height] <;> omega
          · simp [uTree, UNode.height, UNode.child] <;> omega
          · simp only [uTree, UNode.arity, List.headD_cons]
            exact pow_pos (by omega) _
        · have hk : (uTree c1).kind (UNode.sigma ((K', g') :: ks') tab s (fr :: ctx')) = .const := by
            simp [uTree, UNode.kind, sigOKU, hK]
          simp [UTree.IsLeaf, hk]
  | bfProd y ctx =>
    cases ctx with
    | nil => simp [UTree.IsLeaf, uTree, UNode.kind]
    | cons fr ctx' =>
      have hk : (uTree c1).kind (UNode.bfProd y (fr :: ctx')) = .prod := by
        simp [uTree, UNode.kind]
      simp only [UTree.IsLeaf, hk]
      refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
      · simp [uTree, UNode.height] <;> omega
      · simp only [uTree, UNode.child]
        refine lt_of_le_of_lt (UNHeight_oracle_le _ _ _) ?_
        simp [uTree, UNode.height] <;> omega
  | classSum fr ctx A z =>
    have hk : (uTree c1).kind (UNode.classSum fr ctx A z) = .sum := by
      simp [uTree, UNode.kind]
    simp only [UTree.IsLeaf, hk]
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
    · simp [uTree, UNode.height] <;> omega
    · simp [uTree, UNode.height, UNode.child] <;> omega
  | classProd fr ctx A z y =>
    have hk : (uTree c1).kind (UNode.classProd fr ctx A z y) = .prod := by
      simp [uTree, UNode.kind]
    simp only [UTree.IsLeaf, hk]
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
    · simp [uTree, UNode.height] <;> omega
    · simp [uTree, UNode.height, UNode.child] <;> omega
  | lineSum fr ctx a w =>
    have hk : (uTree c1).kind (UNode.lineSum fr ctx a w) = .sum := by
      simp [uTree, UNode.kind]
    simp only [UTree.IsLeaf, hk]
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
    · simp [uTree, UNode.height] <;> omega
    · simp [uTree, UNode.height, UNode.child] <;> omega
  | lineProd fr ctx a w y =>
    have hk : (uTree c1).kind (UNode.lineProd fr ctx a w y) = .prod := by
      simp [uTree, UNode.kind]
    simp only [UTree.IsLeaf, hk]
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
    · simp [uTree, UNode.height] <;> omega
    · simp only [uTree, UNode.child]
      exact lt_of_lt_of_le (UNHeight_vertex_lt _ _ _ _) (by simp [uTree, UNode.height])
  | rtSumS sd c w =>
    have hk : (uTree c1).kind (UNode.rtSumS sd c w) = .sum := by
      simp [uTree, UNode.kind]
    simp only [UTree.IsLeaf, hk]
    refine ⟨fun _ => ⟨?_, fun k _ => ?_⟩, fun h => by simp at h⟩
    · simp [uTree, UNode.height]
    · rw [show (uTree c1).child (UNode.rtSumS sd c w) k =
          (if agreeS sd c (getL w) k then UNode.ev (c, digitsS sd c k) else UNode.cst 0) from rfl]
      split <;> simp [uTree, UNode.height]

end RingCSP.Unif
