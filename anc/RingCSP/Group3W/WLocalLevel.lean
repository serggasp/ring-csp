module

public import RingCSP.Group3W.WLocalMerge
public import RingCSP.Alg.NodeLocalLevel

@[expose] public section

namespace RingCSP.Group3W

open RingCSP.Rcsp RingCSP.Front RingCSP.Alg

variable {R : Type} [CommRing R]

theorem wframeCG_Z (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) (hmu : ∀ v < fr.bN, fr.mu v < fr.g)
    (hpi : ∀ a < fr.g, fr.piF a < fr.K) : (wframeCG fr env).Z = (wbaseCG fr env).Z := by
  unfold wframeCG wlineCG
  rw [CG.cmerge_Z _ fr.K fr.piF hpi, CG.cmerge_Z _ fr.g fr.mu hmu]

private theorem WLocalLevel_getL_listOf (n : ℕ) (w : ℕ → ℕ) (a : ℕ) (ha : a < n) :
    getL (listOf n w) a = w a := by
  simp [getL, listOf, List.getD_eq_getElem?_getD, ha]

private theorem WLocalLevel_listOf_length (n : ℕ) (w : ℕ → ℕ) : (listOf n w).length = n := by
  simp [listOf]

theorem wlocalRec_root (ks : List ℕ) (G : RCNF) :
    wTree.LocalRec (wmean (R := R)) (Node.root ks G) := by
  unfold TreeSpec.LocalRec
  simp only [wTree, Node.kind]
  cases ks with
  | nil => simp [rootOK, wmean, Node.leafVal]
  | cons K ks =>
    by_cases hK : 1 ≤ K
    · have hr : rootOK (K :: ks) = true := by simp [rootOK, hK]
      simp only [hr, ite_true]
      refine ⟨?_, fun k _ => ?_⟩
      · simp only [Node.arity, List.headD]
        exact Nat.pow_pos (by omega)
      · simp only [wChild, Node.child, wmean, hr, ite_true, List.tail, List.headD, wenvCtx]
        rw [wframeCG_Z]
        · rfl
        · intro v _
          simp only [genFrame, Frame.mu, Frame.g, Frame.pi]
          exact blockNat_lt _ (by rw [WLocalLevel_listOf_length]; positivity) _ _
        · intro a ha
          simp only [genFrame, Frame.g, Frame.pi, Frame.piF, Frame.K,
            WLocalLevel_listOf_length] at ha ⊢
          rw [WLocalLevel_getL_listOf _ _ _ ha]
          exact groupMap_lt _ _ _ _ hK ha
    · have hr : rootOK (K :: ks) = false := by simp [rootOK, hK]
      simp [hr, wmean, Node.leafVal]

theorem wlocalRec_sigma (ks : List ℕ) (s : ℕ) (ctx : Ctx) :
    wTree.LocalRec (wmean (R := R)) (Node.sigma ks s ctx) := by
  unfold TreeSpec.LocalRec
  simp only [wTree, Node.kind]
  rcases ks with _ | ⟨K', ks⟩
  · simp [sigOK, wmean, Node.leafVal]
  rcases ctx with _ | ⟨fr, ctx⟩
  · simp [sigOK, wmean, Node.leafVal]
  by_cases hK : 1 ≤ K'
  · have hr : sigOK (K' :: ks) (fr :: ctx) = true := by simp [sigOK, hK]
    simp only [hr, ite_true]
    refine ⟨?_, fun k _ => ?_⟩
    · simp only [Node.arity, List.headD]
      exact Nat.pow_pos (by omega)
    · simp only [wChild, Node.child, wmean, hK, ite_true, List.tail]
      rw [wframeCG_Z]
      · simp only [sigFrame, wbaseCG_amp, List.headD, WLocalLevel_listOf_length]
      · intro v hv
        simp only [sigFrame, Frame.mu, Frame.g, Frame.pi, Frame.bN] at hv ⊢
        exact rowMapN_lt _ _ _ hv
      · intro a ha
        simp only [sigFrame, Frame.g, Frame.pi, Frame.piF, Frame.K, List.headD,
          WLocalLevel_listOf_length] at ha ⊢
        rw [WLocalLevel_getL_listOf _ _ _ ha]
        exact groupMap_lt _ _ _ _ hK ha
  · have hr : sigOK (K' :: ks) (fr :: ctx) = false := by simp [sigOK, hK]
    simp [hr, hK, wmean, Node.leafVal]

private theorem WLocalLevel_le_foldr_max (l : List ℕ) (x : ℕ) (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

private theorem WLocalLevel_tbl_le (T : List (List ℕ)) (a b : ℕ) : tbl T a b ≤ maxTable T := by
  unfold tbl maxTable
  by_cases ha : a < T.length
  · rw [List.getD_eq_getElem _ _ ha]
    by_cases hb : b < T[a].length
    · rw [List.getD_eq_getElem _ _ hb]
      refine le_trans (WLocalLevel_le_foldr_max _ _ (List.getElem_mem hb)) ?_
      exact WLocalLevel_le_foldr_max _ _ (List.mem_map.2 ⟨T[a], List.getElem_mem ha, rfl⟩)
    · rw [List.getD_eq_default _ _ (show T[a].length ≤ b by omega)]; exact Nat.zero_le _
  · rw [List.getD_eq_default _ _ (show T.length ≤ a by omega)]
    simp

private theorem WLocalLevel_tbl_tableOf (K : ℕ) (d : ℕ → ℕ → ℕ) (a b : ℕ) (ha : a < K)
    (hb : b < K) : tbl (tableOf K d) a b = d a b := by
  simp [tbl, tableOf, List.getD_eq_getElem?_getD, ha, hb]

private theorem WLocalLevel_gridD (g : ℕ) (dN : ℕ → ℕ → ℕ) (e : Sym2 (Grid.Cell g))
    (he : ¬ e.IsDiag) : ∃ a b, a < b ∧ b < g * g ∧ gridD g dN e = dN a b := by
  induction e using Sym2.ind with
  | h x y =>
    have hxy : x ≠ y := fun h => he (Sym2.mk_isDiag_iff.2 h)
    have hne : (finProdFinEquiv x).val ≠ (finProdFinEquiv y).val :=
      fun h => hxy (finProdFinEquiv.injective (Fin.ext h))
    refine ⟨min (finProdFinEquiv x).val (finProdFinEquiv y).val,
      max (finProdFinEquiv x).val (finProdFinEquiv y).val, min_lt_max.2 hne,
      max_lt (finProdFinEquiv x).isLt (finProdFinEquiv y).isLt, ?_⟩
    rfl

private theorem WLocalLevel_amp (fr : Frame) (env : ℕ → (ℕ → ℕ) → R) (K' : ℕ)
    (hK : fr.K = K' ^ 6 * K' ^ 6) (hpos : ∀ a b, a < b → b < fr.K → 0 < fr.d a b) :
    (wframeCG fr env).Z = ∑ k ∈ Finset.range (2 ^ nRect (K' ^ 6)),
      (ampBase (K' ^ 6) (tbl (tableOf fr.K fr.d)) (lamOf (tableOf fr.K fr.d)) k.testBit
        (wframeCG fr env).F).Z := by
  set g := K' ^ 6 with hg
  set T := tableOf fr.K fr.d with hTdef
  have hT : ∀ a b, a < b → b < g * g → tbl T a b = fr.d a b := fun a b hab hb =>
    WLocalLevel_tbl_tableOf _ _ _ _ (by omega) (by omega)
  have hZ1 : (wframeCG fr env).Z = (⟨g * g, tbl T, (wframeCG fr env).F⟩ : CG R).Z :=
    CG_Z_congr _ _ hK (fun a b hab hb => (hT a b hab (by rw [← hK]; exact hb)).symm)
      (fun _ _ => rfl)
  rw [hZ1, ← ZNF_nfEnvOf]
  have hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < gridD g (tbl T) e := by
    intro e he
    obtain ⟨a, b, hab, hb, h⟩ := WLocalLevel_gridD g (tbl T) e he
    rw [h, hT a b hab hb]
    exact hpos a b hab (by rw [hK]; exact hb)
  have hdle : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → gridD g (tbl T) e ≤ 2 ^ lamOf T := by
    intro e he
    obtain ⟨a, b, hab, hb, h⟩ := WLocalLevel_gridD g (tbl T) e he
    rw [h]
    calc tbl T a b ≤ maxTable T := WLocalLevel_tbl_le T a b
      _ ≤ 2 ^ Nat.clog 2 (maxTable T) := Nat.le_pow_clog (by norm_num) _
      _ ≤ 2 ^ lamOf T := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  dsimp only
  rw [ZNF_eq_sum_sigma g (tbl T) (lamOf T) hd hdle]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← twoMerge_ampBase_Z g (tbl T) (lamOf T) hd k.testBit (wframeCG fr env).F 1 (fun _ => 0)
    (fun _ _ => Nat.one_pos)]
  unfold twoMerge
  rw [CG.cmerge_Z _ 1 (fun _ => 0) (fun _ _ => Nat.one_pos),
    CG.cmerge_Z _ g _ (fun a ha => rowMapN_lt g _ a ha)]

theorem wlocalRec_znf (ks : List ℕ) (ctx : Ctx) :
    wTree.LocalRec (wmean (R := R)) (Node.znf ks ctx) := by
  unfold TreeSpec.LocalRec
  rcases ctx with _ | ⟨fr, ctx⟩
  · simp [wTree, Node.kind, wmean, Node.leafVal]
  simp only [wTree, Node.kind]
  by_cases h : ampOK ks fr = true
  · rcases ks with _ | ⟨K', ks⟩
    · simp [ampOK] at h
    have h' := h
    simp only [ampOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
    obtain ⟨⟨hK1, hK⟩, hall⟩ := h'
    have hpos : ∀ a b, a < b → b < fr.K → 0 < fr.d a b := fun a b hab hb =>
      hall (a, b) ((mem_pairs _ _ _).2 ⟨hab, hb⟩)
    simp only [wChild, wmean, Node.arity, Node.child, h, ite_true, List.headD, hK1, wenvCtx_cons]
    exact WLocalLevel_amp fr (wenvCtx ctx) K' hK hpos
  · simp only [wChild, wmean, Node.arity, Node.child, h, Bool.false_eq_true, ite_false, wenvCtx_cons]
    rw [CG.Z_eq_flat]
    rfl

end RingCSP.Group3W
