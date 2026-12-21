module

public import RingCSP.Unif.UNodeMean
public import RingCSP.Unif.UNBlock
public import RingCSP.Alg.NodeLocalLevel
public import RingCSP.Alg.CMergeZ

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

variable {R : Type} [CommRing R] (env : UO → R) (c1 : ℕ)

private theorem UNLocLevel_frameCG_Z (fr : UFrame) (envC : ℕ → (ℕ → ℕ) → R)
    (hmu : ∀ v < fr.bN, fr.mu v < fr.g) (hpi : ∀ a < fr.g, fr.piF a < fr.K) :
    (fr.frameCG env envC).Z = (fr.baseCG env envC).Z := by
  unfold UFrame.frameCG UFrame.lineCG
  rw [CG.cmerge_Z _ fr.K fr.piF hpi, CG.cmerge_Z _ fr.g fr.mu hmu]

private theorem UNLocLevel_getL_listOf (n : ℕ) (w : ℕ → ℕ) (a : ℕ) (ha : a < n) :
    getL (listOf n w) a = w a := by
  simp [getL, listOf, List.getD_eq_getElem?_getD, ha]

private theorem UNLocLevel_listOf_length (n : ℕ) (w : ℕ → ℕ) : (listOf n w).length = n := by
  simp [listOf]

theorem localRec_root (ks : List (ℕ × ℕ)) (sd : SData) :
    (uTree c1).LocalRec env (UNode.mean env) (.root ks sd) := by
  unfold UTree.LocalRec
  simp only [uTree, UNode.kind]
  rcases ks with _ | ⟨⟨K, g⟩, ks⟩
  · simp [rootOKU, UNode.mean, UNode.cval]
  by_cases hK : 1 ≤ K
  · have hr : rootOKU ((K, g) :: ks) = true := by simp [rootOKU, hK]
    simp only [hr, ite_true]
    refine ⟨?_, fun k _ => ?_⟩
    · simp only [UNode.arity, List.headD]
      exact Nat.pow_pos (by omega)
    · simp only [UNode.child, UNode.mean, hr, ite_true, List.tail, List.headD]
      rw [UNLocLevel_frameCG_Z]
      · rfl
      · intro v _
        simp only [genFrameU, UFrame.mu, UFrame.g, UFrame.pi, UNLocLevel_listOf_length]
        exact blockS_lt _ (by positivity) _ _
      · intro a ha
        simp only [genFrameU, UFrame.g, UFrame.pi, UFrame.piF, UFrame.K,
          UNLocLevel_listOf_length] at ha ⊢
        rw [UNLocLevel_getL_listOf _ _ _ ha]
        exact groupMap_lt _ _ _ _ hK ha
  · have hr : rootOKU ((K, g) :: ks) = false := by simp [rootOKU, hK]
    simp [hr, UNode.mean, UNode.cval]

theorem localRec_sigma (ks : List (ℕ × ℕ)) (tab : PTab) (s : ℕ) (ctx : UCtx) :
    (uTree c1).LocalRec env (UNode.mean env) (.sigma ks tab s ctx) := by
  unfold UTree.LocalRec
  simp only [uTree, UNode.kind]
  rcases ks with _ | ⟨⟨K', g'⟩, ks⟩
  · rcases ctx with _ | ⟨fr, ctx⟩ <;> simp [sigOKU, UNode.mean, UNode.cval]
  rcases ctx with _ | ⟨fr, ctx⟩
  · simp [sigOKU, UNode.mean, UNode.cval]
  by_cases hK : 1 ≤ K'
  · have hr : sigOKU ((K', g') :: ks) (fr :: ctx) = true := by simp [sigOKU, hK]
    simp only [hr, ite_true]
    refine ⟨?_, fun k _ => ?_⟩
    · simp only [UNode.arity, List.headD]
      exact Nat.pow_pos (by omega)
    · simp only [UNode.child, UNode.mean, hr, ite_true, List.tail]
      rw [UNLocLevel_frameCG_Z]
      · simp only [ampFrame, UFrame.baseCG_amp, List.headD, UNLocLevel_listOf_length]
      · intro v hv
        simp only [ampFrame, UFrame.mu, UFrame.g, UFrame.pi, UFrame.bN] at hv ⊢
        exact rowMapN_lt _ _ _ hv
      · intro a ha
        simp only [ampFrame, UFrame.g, UFrame.pi, UFrame.piF, UFrame.K, List.headD,
          UNLocLevel_listOf_length] at ha ⊢
        rw [UNLocLevel_getL_listOf _ _ _ ha]
        exact groupMap_lt _ _ _ _ hK ha
  · have hr : sigOKU ((K', g') :: ks) (fr :: ctx) = false := by simp [sigOKU, hK]
    simp [hr, UNode.mean, UNode.cval]

theorem localRec_ampSum (ks : List (ℕ × ℕ)) (tab : PTab) (ctx : UCtx) :
    (uTree c1).LocalRec env (UNode.mean env) (.ampSum ks tab ctx) := by
  unfold UTree.LocalRec
  rcases ctx with _ | ⟨fr, ctx⟩
  · simp [uTree, UNode.kind, UNode.mean, UNode.cval]
  simp only [uTree, UNode.kind, UNode.arity, UNode.child, UNode.mean]

/-- The `znf` nodes that are not amplified (brute force, or empty context). -/
theorem localRec_znf_bf (ks : List (ℕ × ℕ)) (ctx : UCtx)
    (h : ∀ fr ctx', ctx = fr :: ctx' → ampOKU ks fr = false) :
    (uTree c1).LocalRec env (UNode.mean env) (.znf ks ctx) := by
  unfold UTree.LocalRec
  rcases ctx with _ | ⟨fr, ctx⟩
  · simp [uTree, UNode.kind, UNode.mean, UNode.cval]
  have hf := h fr ctx rfl
  simp only [uTree, UNode.kind, UNode.mean, UNode.arity, UNode.child, hf, Bool.false_eq_true,
    ite_false, envCtxU_cons]
  rw [CG.Z_eq_flat]
  rfl

end RingCSP.Unif
