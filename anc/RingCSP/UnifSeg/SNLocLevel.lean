module

public import RingCSP.UnifSeg.SNodeMean
public import RingCSP.Unif.UNLocLevel

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

variable {R : Type} [CommRing R] (env : UO → R) (c1 cp : ℕ)

private theorem SNLocLevel_frameCG_Z (fr : SFrame) (envC : ℕ → (ℕ → ℕ) → R)
    (hmu : ∀ v < fr.bN, fr.mu v < fr.g) (hpi : ∀ a < fr.g, fr.piF a < fr.K) :
    (fr.frameCG env envC).Z = (fr.baseCG env envC).Z := by
  unfold SFrame.frameCG SFrame.lineCG
  rw [CG.cmerge_Z _ fr.K fr.piF hpi, CG.cmerge_Z _ fr.g fr.mu hmu]

private theorem SNLocLevel_getL_listOf (n : ℕ) (w : ℕ → ℕ) (a : ℕ) (ha : a < n) :
    getL (listOf n w) a = w a := by
  simp [getL, listOf, List.getD_eq_getElem?_getD, ha]

private theorem SNLocLevel_listOf_length (n : ℕ) (w : ℕ → ℕ) : (listOf n w).length = n := by
  simp [listOf]

private theorem SNLocLevel_hK_cons (K g l : ℕ) (ks : List SLevel) :
    hK ((K, g, l) :: ks) = K ∧ hG ((K, g, l) :: ks) = g := ⟨rfl, rfl⟩

theorem localRecS_root (ks : List SLevel) (pad : List Unit) (sd : SData) :
    (uTreeS c1 cp).LocalRec env (SNode.mean env) (.root ks pad sd) := by
  unfold UTree.LocalRec
  simp only [uTreeS, SNode.kind]
  rcases ks with _ | ⟨⟨K, g, l⟩, ks⟩
  · simp [rootOKS, SNode.mean, SNode.cval]
  by_cases h1 : 1 ≤ K
  · have hr : rootOKS ((K, g, l) :: ks) = true := by simp [rootOKS, h1]
    obtain ⟨hK', -⟩ := SNLocLevel_hK_cons K g l ks
    simp only [hr, ite_true]
    refine ⟨?_, fun k _ => ?_⟩
    · simp only [SNode.arity, hK']
      exact Nat.pow_pos (by omega)
    · simp only [SNode.child, SNode.mean, hr, ite_true, List.tail, hK']
      rw [SNLocLevel_frameCG_Z]
      · rfl
      · intro v _
        simp only [genFrameS, SFrame.mu, SFrame.g, SFrame.pi, SNLocLevel_listOf_length]
        exact blockS_lt _ (by positivity) _ _
      · intro a ha
        simp only [genFrameS, SFrame.g, SFrame.pi, SFrame.piF, SFrame.K,
          SNLocLevel_listOf_length] at ha ⊢
        rw [SNLocLevel_getL_listOf _ _ _ ha]
        exact groupMap_lt _ _ _ _ h1 ha
  · have hr : rootOKS ((K, g, l) :: ks) = false := by simp [rootOKS, h1]
    simp [hr, SNode.mean, SNode.cval]

theorem localRecS_sigma (ks : List SLevel) (pad : List Unit) (st : STab) (s : ℕ) (ctx : SCtx) :
    (uTreeS c1 cp).LocalRec env (SNode.mean env) (.sigma ks pad st s ctx) := by
  unfold UTree.LocalRec
  simp only [uTreeS, SNode.kind]
  rcases ks with _ | ⟨⟨K', g', l'⟩, ks⟩
  · rcases ctx with _ | ⟨fr, ctx⟩ <;> simp [sigOKS, SNode.mean, SNode.cval]
  rcases ctx with _ | ⟨fr, ctx⟩
  · simp [sigOKS, SNode.mean, SNode.cval]
  by_cases h1 : 1 ≤ K'
  · have hr : sigOKS ((K', g', l') :: ks) (fr :: ctx) = true := by simp [sigOKS, h1]
    obtain ⟨hK', hG'⟩ := SNLocLevel_hK_cons K' g' l' ks
    simp only [hr, ite_true]
    refine ⟨?_, fun k _ => ?_⟩
    · simp only [SNode.arity, hG', hK']
      exact Nat.pow_pos (by omega)
    · simp only [SNode.child, SNode.mean, hr, ite_true, List.tail]
      rw [SNLocLevel_frameCG_Z]
      · simp only [ampFrameS, SFrame.baseCG_amp, SNLocLevel_listOf_length, hG', hK']
      · intro v hv
        simp only [ampFrameS, SFrame.mu, SFrame.g, SFrame.pi, SFrame.bN, hG', hK'] at hv ⊢
        exact rowMapN_lt _ _ _ hv
      · intro a ha
        simp only [ampFrameS, SFrame.g, SFrame.pi, SFrame.piF, SFrame.K,
          SNLocLevel_listOf_length, hG', hK'] at ha ⊢
        rw [SNLocLevel_getL_listOf _ _ _ ha]
        exact groupMap_lt _ _ _ _ h1 ha
  · have hr : sigOKS ((K', g', l') :: ks) (fr :: ctx) = false := by simp [sigOKS, h1]
    simp [hr, SNode.mean, SNode.cval]

theorem localRecS_ampSum (ks : List SLevel) (pad : List Unit) (st : STab) (ctx : SCtx) :
    (uTreeS c1 cp).LocalRec env (SNode.mean env) (.ampSum ks pad st ctx) := by
  unfold UTree.LocalRec
  rcases ctx with _ | ⟨fr, ctx⟩
  · simp [uTreeS, SNode.kind, SNode.mean, SNode.cval]
  simp only [uTreeS, SNode.kind, SNode.arity, SNode.child, SNode.mean]

/-- The `znf` nodes that are not amplified (brute force, or empty context). -/
theorem localRecS_znf_bf (ks : List SLevel) (pad : List Unit) (ctx : SCtx)
    (h : ∀ fr ctx', ctx = fr :: ctx' → ampOKS ks fr = false) : (uTreeS c1 cp).LocalRec env (SNode.mean env) (.znf ks pad ctx) := by
  unfold UTree.LocalRec
  rcases ctx with _ | ⟨fr, ctx⟩
  · simp [uTreeS, SNode.kind, SNode.mean, SNode.cval]
  have hf := h fr ctx rfl
  simp only [uTreeS, SNode.kind, SNode.mean, SNode.arity, SNode.child, hf, Bool.false_eq_true,
    ite_false, envCtxS_cons]
  rw [CG.Z_eq_flat]
  rfl

end RingCSP.UnifSeg
