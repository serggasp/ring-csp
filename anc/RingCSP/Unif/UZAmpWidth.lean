module

public import RingCSP.Unif.UZDefs
public import RingCSP.Unif.UNExpEq
public import RingCSP.Alg.SizeAmpLine
public import RingCSP.Rcsp.SqrtWidths
public import RingCSP.Rcsp.SqrtDecomp
public import RingCSP.Rcsp.GridWidths
public import RingCSP.Rcsp.GridInner
public import RingCSP.Alg.NodeLocalLevel

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

private theorem UZAmpWidth_tbl (N : ℕ) (d : ℕ → ℕ → ℕ) (a b : ℕ) (ha : a < N) (hb : b < N) :
    tbl (tableOf N d) a b = d a b := by
  simp [tbl, tableOf, ha, hb]

/-! ### The numbering of the expanded instance (copied from `ExpBridge`) -/

/-- The numbering of the vertices of the expanded instance. -/
private def UZAmpWidth_f (g : ℕ) : Grid.XV g → Fin (g * g + 2 * nRect g)
  | .inl a => ⟨(finProdFinEquiv a).val, by have := (finProdFinEquiv a).isLt; omega⟩
  | .inr (.inl q) => ⟨g * g + rectIdx q, by have := rectIdx_lt q; omega⟩
  | .inr (.inr q) => ⟨g * g + nRect g + rectIdx q, by have := rectIdx_lt q; omega⟩

private lemma UZAmpWidth_f_bij (g : ℕ) : Function.Bijective (UZAmpWidth_f g) := by
  constructor
  · intro u v h
    have h' := congrArg Fin.val h
    rcases u with a | q | q <;> rcases v with b | q' | q' <;> simp only [UZAmpWidth_f] at h'
    · rw [finProdFinEquiv.injective (Fin.ext h')]
    · have := (finProdFinEquiv a).isLt; omega
    · have := (finProdFinEquiv a).isLt; omega
    · have := (finProdFinEquiv b).isLt; omega
    · rw [rectIdx_injective g (by omega : rectIdx q = rectIdx q')]
    · have := rectIdx_lt q; omega
    · have := (finProdFinEquiv b).isLt; omega
    · have := rectIdx_lt q'; omega
    · rw [rectIdx_injective g (by omega : rectIdx q = rectIdx q')]
  · intro k
    by_cases h1 : k.val < g * g
    · refine ⟨.inl (finProdFinEquiv.symm ⟨k.val, h1⟩), Fin.ext ?_⟩
      simp [UZAmpWidth_f]
      exact Nat.mod_add_div _ _
    · by_cases h2 : k.val < g * g + nRect g
      · obtain ⟨q, hq⟩ := rectIdx_surj (g := g) (k.val - g * g) (by omega)
        exact ⟨.inr (.inl q), Fin.ext (by simp only [UZAmpWidth_f]; omega)⟩
      · obtain ⟨q, hq⟩ := rectIdx_surj (g := g) (k.val - g * g - nRect g) (by omega)
        exact ⟨.inr (.inr q), Fin.ext (by simp only [UZAmpWidth_f]; omega)⟩

private lemma UZAmpWidth_div {g : ℕ} (a : Grid.Cell g) :
    (finProdFinEquiv a).val / g = a.1.val ∧ (finProdFinEquiv a).val % g = a.2.val := by
  have hg : 0 < g := by have := a.1.isLt; omega
  rw [finProdFinEquiv_apply_val]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt a.2.isLt, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2.isLt]

private lemma UZAmpWidth_aligned {g : ℕ} (a b : Grid.Cell g) :
    alignedN g (finProdFinEquiv a) (finProdFinEquiv b) ↔ Grid.AlignedE s(a, b) := by
  obtain ⟨ha1, ha2⟩ := UZAmpWidth_div a
  obtain ⟨hb1, hb2⟩ := UZAmpWidth_div b
  simp only [alignedN, Grid.AlignedE, Sym2.map_mk, Sym2.mk_isDiag_iff, ha1, ha2, hb1, hb2,
    Fin.val_inj, ne_eq, EmbeddingLike.apply_eq_iff_eq]

private lemma UZAmpWidth_dc {g : ℕ} (dN : ℕ → ℕ → ℕ) (a b : Grid.Cell g) :
    dcN dN (finProdFinEquiv a) (finProdFinEquiv b) = gridD g dN s(a, b) := rfl

private lemma UZAmpWidth_lk (o : Bool) : lkN o = (Grid.lk o).val := by cases o <;> rfl
private lemma UZAmpWidth_rk (o : Bool) : rkN o = (Grid.rk o).val := by cases o <;> rfl

private lemma UZAmpWidth_cellL {g : ℕ} (dN : ℕ → ℕ → ℕ) (o : Bool) (q : Grid.Rect g)
    (a : Grid.Cell g) :
    cellLN g dN o (rectIdx q) (finProdFinEquiv a) = Grid.cellL (gridD g dN) o q a := by
  have h0 : cornerN g (rectIdx q) 0 = (finProdFinEquiv (q.corner 0)).val := cornerN_rectIdx q 0
  have h1 : cornerN g (rectIdx q) (lkN o) = (finProdFinEquiv (q.corner (Grid.lk o))).val := by
    rw [UZAmpWidth_lk]; exact cornerN_rectIdx q _
  simp only [cellLN, Grid.cellL, h0, h1, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq,
    d1N_rectIdx, d2N_rectIdx]

private lemma UZAmpWidth_cellR {g : ℕ} (dN : ℕ → ℕ → ℕ) (o : Bool) (q : Grid.Rect g)
    (a : Grid.Cell g) :
    cellRN g dN o (rectIdx q) (finProdFinEquiv a) = Grid.cellR (gridD g dN) o q a := by
  have h0 : cornerN g (rectIdx q) 3 = (finProdFinEquiv (q.corner 3)).val := cornerN_rectIdx q 3
  have h1 : cornerN g (rectIdx q) (rkN o) = (finProdFinEquiv (q.corner (Grid.rk o))).val := by
    rw [UZAmpWidth_rk]; exact cornerN_rectIdx q _
  simp only [cellRN, Grid.cellR, h0, h1, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq,
    d1N_rectIdx, d2N_rectIdx]

private lemma UZAmpWidth_xsz {g : ℕ} (dN : ℕ → ℕ → ℕ) (o : Bool) (r : ℕ → ℕ) (u v : Grid.XV g) :
    xszN g dN o r (UZAmpWidth_f g u) (UZAmpWidth_f g v) =
      Grid.xsz (gridD g dN) o (fun q => r (rectIdx q)) u v := by
  rcases u with a | q | q <;> rcases v with b | q' | q'
  · have ha := (finProdFinEquiv a).isLt
    have hb := (finProdFinEquiv b).isLt
    simp only [UZAmpWidth_f, xszN, ha, hb, ite_true, Grid.xsz, UZAmpWidth_aligned, UZAmpWidth_dc]
  · have ha := (finProdFinEquiv a).isLt
    have hq := rectIdx_lt q'
    simp only [UZAmpWidth_f, xszN, ha, ite_true, Grid.xsz,
      show ¬ (g * g + rectIdx q' < g * g) by omega,
      show g * g + rectIdx q' < g * g + nRect g by omega, ite_false, Nat.add_sub_cancel_left]
    exact UZAmpWidth_cellL dN o q' a
  · have ha := (finProdFinEquiv a).isLt
    have hq := rectIdx_lt q'
    simp only [UZAmpWidth_f, xszN, ha, ite_true, Grid.xsz,
      show ¬ (g * g + nRect g + rectIdx q' < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g + nRect g) by omega, ite_false,
      show g * g + nRect g + rectIdx q' - g * g - nRect g = rectIdx q' by omega]
    exact UZAmpWidth_cellR dN o q' a
  · have hb := (finProdFinEquiv b).isLt
    have hq := rectIdx_lt q
    simp only [UZAmpWidth_f, xszN, hb, ite_true, Grid.xsz,
      show ¬ (g * g + rectIdx q < g * g) by omega,
      show g * g + rectIdx q < g * g + nRect g by omega, ite_false, Nat.add_sub_cancel_left]
    exact UZAmpWidth_cellL dN o q b
  · have hq := rectIdx_lt q
    have hq' := rectIdx_lt q'
    simp only [UZAmpWidth_f, xszN, Grid.xsz,
      show ¬ (g * g + rectIdx q < g * g) by omega,
      show g * g + rectIdx q < g * g + nRect g by omega,
      show ¬ (g * g + rectIdx q' < g * g) by omega,
      show g * g + rectIdx q' < g * g + nRect g by omega, ite_true, ite_false]
  · have hq := rectIdx_lt q
    have hq' := rectIdx_lt q'
    simp only [UZAmpWidth_f, xszN, Grid.xsz,
      show ¬ (g * g + rectIdx q < g * g) by omega,
      show g * g + rectIdx q < g * g + nRect g by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g + nRect g) by omega, ite_true, ite_false,
      show g * g + nRect g + rectIdx q' - g * g - nRect g = rectIdx q' by omega,
      Nat.add_sub_cancel_left, (rectIdx_injective g).eq_iff]
  · have hb := (finProdFinEquiv b).isLt
    have hq := rectIdx_lt q
    simp only [UZAmpWidth_f, xszN, hb, ite_true, Grid.xsz,
      show ¬ (g * g + nRect g + rectIdx q < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q < g * g + nRect g) by omega, ite_false,
      show g * g + nRect g + rectIdx q - g * g - nRect g = rectIdx q by omega]
    exact UZAmpWidth_cellR dN o q b
  · have hq := rectIdx_lt q
    have hq' := rectIdx_lt q'
    simp only [UZAmpWidth_f, xszN, Grid.xsz,
      show ¬ (g * g + rectIdx q' < g * g) by omega,
      show g * g + rectIdx q' < g * g + nRect g by omega,
      show ¬ (g * g + nRect g + rectIdx q < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q < g * g + nRect g) by omega, ite_true, ite_false,
      show g * g + nRect g + rectIdx q - g * g - nRect g = rectIdx q by omega,
      Nat.add_sub_cancel_left, (rectIdx_injective g).eq_iff]
  · have hq := rectIdx_lt q
    have hq' := rectIdx_lt q'
    simp only [UZAmpWidth_f, xszN, Grid.xsz,
      show ¬ (g * g + nRect g + rectIdx q < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q < g * g + nRect g) by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g + nRect g) by omega, ite_false]

private lemma UZAmpWidth_rowMap {g : ℕ} (o : Bool) (v : Grid.XV g) :
    rowMapN g o (UZAmpWidth_f g v) = (Grid.rowMap o v).val := by
  rcases v with a | q | q
  · have ha := (finProdFinEquiv a).isLt
    obtain ⟨h1, h2⟩ := UZAmpWidth_div a
    simp only [UZAmpWidth_f, rowMapN, ha, ite_true, Grid.rowMap, Grid.lineOf, h1, h2]
    cases o <;> rfl
  · have hq := rectIdx_lt q
    simp only [UZAmpWidth_f, rowMapN, show ¬ (g * g + rectIdx q < g * g) by omega,
      show g * g + rectIdx q < g * g + nRect g by omega, ite_true, ite_false,
      Nat.add_sub_cancel_left, rectAt_rectIdx, Grid.rowMap]
    cases o <;> rfl
  · have hq := rectIdx_lt q
    simp only [UZAmpWidth_f, rowMapN, show ¬ (g * g + nRect g + rectIdx q < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q < g * g + nRect g) by omega, ite_false,
      show g * g + nRect g + rectIdx q - g * g - nRect g = rectIdx q by omega,
      rectAt_rectIdx, Grid.rowMap]
    cases o <;> rfl

private noncomputable def UZAmpWidth_σ (g : ℕ) : Grid.XV g ≃ Fin (g * g + 2 * nRect g) :=
  Equiv.ofBijective _ (UZAmpWidth_f_bij g)

/-! ### Relabelling merged domain sizes -/

private theorem UZAmpWidth_prod_relabel {O O' : Type} (G : GI O) (H : GI O') {κ : Type}
    [Fintype κ] [DecidableEq κ] (πG : G.ι → κ) (πH : H.ι → κ) (σ : H.ι ≃ G.ι)
    (hπ : ∀ v, πG (σ v) = πH v)
    (hD : ∀ e : H.Edge, Fintype.card (G.D (e.1.map σ)) = Fintype.card (H.D e.1)) (E : Sym2 κ) :
    ∏ e : G.edgesOver πG E, Fintype.card (G.D e.1.1) =
      ∏ e : H.edgesOver πH E, Fintype.card (H.D e.1.1) := by
  have hπ' : πG ∘ σ = πH := funext hπ
  have hπ'' : πH ∘ σ.symm = πG := by
    funext v; simp only [Function.comp_apply, ← hπ, Equiv.apply_symm_apply]
  let eqv : H.edgesOver πH E ≃ G.edgesOver πG E :=
    { toFun := fun e => ⟨⟨e.1.1.map σ, by rw [Sym2.isDiag_map σ.injective]; exact e.1.2⟩,
        by rw [Sym2.map_map, hπ']; exact e.2⟩
      invFun := fun e => ⟨⟨e.1.1.map σ.symm, by rw [Sym2.isDiag_map σ.symm.injective]; exact e.1.2⟩,
        by rw [Sym2.map_map, hπ'']; exact e.2⟩
      left_inv := fun e => by
        apply Subtype.ext; apply Subtype.ext
        simp only [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id', id_eq]
      right_inv := fun e => by
        apply Subtype.ext; apply Subtype.ext
        simp only [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id', id_eq] }
  symm
  exact Fintype.prod_equiv eqv _ _ (fun e => (hD e.1).symm)

/-! ### The lines of an amplification frame are Part A's merged lines -/

/-- A placeholder for the decomposition functions (they do not affect domain sizes). -/
private def UZAmpWidth_L0 {g : ℕ} : Grid.Rect g → ℕ → ℕ → ℕ → ℤ := fun _ _ _ _ => 0

private theorem UZAmpWidth_cardD {O : Type} (G : GI O) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : G.ι → κ) {E E' : Sym2 κ} (h : E = E') :
    Fintype.card ((G.merge π).D E) = Fintype.card ((G.merge π).D E') := by
  subst h; rfl

private theorem UZAmpWidth_sum_erase (g : ℕ) (a : Fin g) (f : ℕ → ℝ) :
    ∑ b ∈ (Finset.range g).erase a.1, f b = ∑ b ∈ Finset.univ.erase a, f b.1 := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_range.2 a.2),
    Finset.sum_erase_eq_sub (Finset.mem_univ a), Finset.sum_range]

private theorem UZAmpWidth_sum_fin (g : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ Finset.range g, ∑ b ∈ (Finset.range g).erase a, f a b =
      ∑ a : Fin g, ∑ b ∈ Finset.univ.erase a, f a.1 b.1 := by
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun a _ => UZAmpWidth_sum_erase g a (f a)

/-! ### The lines of a generic amplification base -/

private theorem UZAmpWidth_key (g : ℕ) (dN : ℕ → ℕ → ℕ) (o : Bool) (r : ℕ → ℕ)
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < gridD g dN e) (A B : Fin g) :
    (shapeCG (g * g + 2 * nRect g) (xszN g dN o r)).cdProd (rowMapN g o) A B =
      Fintype.card (((Grid.expGI hd o (fun q => r (rectIdx q)) UZAmpWidth_L0 UZAmpWidth_L0).merge
          (Grid.rowMap o)).D s(A, B)) := by
  have hμ : ∀ a < (shapeCG (g * g + 2 * nRect g) (xszN g dN o r)).N, rowMapN g o a < g :=
    fun a ha => rowMapN_lt _ _ a ha
  have h1 : (shapeCG (g * g + 2 * nRect g) (xszN g dN o r)).cdProd (rowMapN g o) A B =
      (cmerge (shapeCG (g * g + 2 * nRect g) (xszN g dN o r)) g (rowMapN g o)).d A B := rfl
  rw [h1, CG.cmerge_d_card _ _ _ hμ A B]
  refine (GI.card_merge_D _ _ _).trans (Eq.trans ?_ (GI.card_merge_D _ _ _).symm)
  refine UZAmpWidth_prod_relabel _ _ _ _ (UZAmpWidth_σ g) ?_ ?_ _
  · intro v
    apply Fin.ext
    exact UZAmpWidth_rowMap _ v
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      show Fintype.card (Fin (toSym2 _ (xszN g dN o r) (Sym2.map (UZAmpWidth_σ g) s(u, v)))) =
        Fintype.card (Fin (Grid.xd _ _ _ s(u, v)))
      rw [Fintype.card_fin, Fintype.card_fin]
      show xszN g dN o r
          (min ((UZAmpWidth_f g u) : ℕ) (UZAmpWidth_f g v))
          (max ((UZAmpWidth_f g u) : ℕ) (UZAmpWidth_f g v)) =
        Grid.xsz (gridD g dN) o (fun q => r (rectIdx q)) u v
      rcases le_total ((UZAmpWidth_f g u) : ℕ) (UZAmpWidth_f g v) with h | h
      · rw [min_eq_left h, max_eq_right h]
        exact UZAmpWidth_xsz dN o r u v
      · rw [min_eq_right h, max_eq_left h]
        exact (UZAmpWidth_xsz dN o r v u).trans (Grid.xsz_comm _ _ _ (v : Grid.XV g) u)

private theorem UZAmpWidth_hd (K : ℕ) (d : ℕ → ℕ → ℕ) (g : ℕ) (hK : K = g * g)
    (hpos : ∀ a b, a < b → b < K → 1 ≤ d a b) :
    ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < gridD g (tbl (tableOf K d)) e := by
  subst hK
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := fun h => he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    have hne : (finProdFinEquiv x).val ≠ (finProdFinEquiv y).val :=
      fun h => hxy (finProdFinEquiv.injective (Fin.ext h))
    have h1 := (finProdFinEquiv x).isLt
    have h2 := (finProdFinEquiv y).isLt
    show 0 < tbl (tableOf (g * g) d) (min (finProdFinEquiv x).val (finProdFinEquiv y).val)
      (max (finProdFinEquiv x).val (finProdFinEquiv y).val)
    rw [UZAmpWidth_tbl _ _ _ _ (lt_of_le_of_lt (min_le_left _ _) h1) (max_lt h1 h2)]
    exact hpos _ _ (min_lt_max.2 hne) (max_lt h1 h2)

private theorem UZAmpWidth_hdle (K : ℕ) (d : ℕ → ℕ → ℕ) (g L : ℕ) (hK : K = g * g)
    (hle : ∀ a b, a < b → b < K → d a b ≤ 2 ^ L) :
    ∀ E : Sym2 (Grid.Cell g), ¬ E.IsDiag → gridD g (tbl (tableOf K d)) E ≤ 2 ^ L := by
  subst hK
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := fun h => he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    have hne : (finProdFinEquiv x).val ≠ (finProdFinEquiv y).val :=
      fun h => hxy (finProdFinEquiv.injective (Fin.ext h))
    have h1 := (finProdFinEquiv x).isLt
    have h2 := (finProdFinEquiv y).isLt
    show tbl (tableOf (g * g) d) (min (finProdFinEquiv x).val (finProdFinEquiv y).val)
      (max (finProdFinEquiv x).val (finProdFinEquiv y).val) ≤ 2 ^ L
    rw [UZAmpWidth_tbl _ _ _ _ (lt_of_le_of_lt (min_le_left _ _) h1) (max_lt h1 h2)]
    exact hle _ _ (min_lt_max.2 hne) (max_lt h1 h2)

private theorem UZAmpWidth_lineD_eq (ks : List (ℕ × ℕ)) (K' g : ℕ) (tab : PTab) (s : ℕ)
    (fr : UFrame) (k : ℕ) :
    (ampFrame ((K', g) :: ks) tab s fr k).lineD =
      (shapeCG (g * g + 2 * nRect g)
        (xszN g (tbl (tableOf fr.K fr.d)) (oU tab g s) (rU (tableOf fr.K fr.d) tab g s))).cdProd
        (rowMapN g (oU tab g s)) := by
  have hl : (listOf g (groupMap g K' k)).length = g := by simp [listOf]
  show (UFrame.amp (tableOf fr.K fr.d) s tab K' (listOf g (groupMap g K' k))).lineD = _
  show (shapeCG ((listOf g (groupMap g K' k)).length * (listOf g (groupMap g K' k)).length +
      2 * nRect (listOf g (groupMap g K' k)).length)
      (xszN (listOf g (groupMap g K' k)).length (tbl (tableOf fr.K fr.d))
        (oU tab (listOf g (groupMap g K' k)).length s)
        (rU (tableOf fr.K fr.d) tab (listOf g (groupMap g K' k)).length s))).cdProd
      (rowMapN (listOf g (groupMap g K' k)).length
        (oU tab (listOf g (groupMap g K' k)).length s)) = _
  rw [hl]

private theorem UZAmpWidth_members (ks : List (ℕ × ℕ)) (K' g : ℕ) (tab : PTab) (s : ℕ)
    (fr : UFrame) (k a : ℕ) :
    (members (ampFrame ((K', g) :: ks) tab s fr k).bN (ampFrame ((K', g) :: ks) tab s fr k).mu
      a).length =
      ((Finset.range (g * g + 2 * nRect g)).filter
        fun v => rowMapN g (oU tab g s) v = a).card := by
  have hl : (listOf g (groupMap g K' k)).length = g := by simp [listOf]
  show (members ((listOf g (groupMap g K' k)).length * (listOf g (groupMap g K' k)).length +
      2 * nRect (listOf g (groupMap g K' k)).length)
      (rowMapN (listOf g (groupMap g K' k)).length
        (oU tab (listOf g (groupMap g K' k)).length s)) a).length = _
  rw [hl]
  rfl

private theorem UZAmpWidth_members_le (g : ℕ) (o : Bool) (a : ℕ) (ha : a < g) :
    ((Finset.range (g * g + 2 * nRect g)).filter fun v => rowMapN g o v = a).card ≤
      g + g ^ 3 := by
  refine le_of_eq_of_le ?_ (Grid.card_lineClass_le o ⟨a, ha⟩)
  have h2 : ((Finset.univ : Finset (Fin (g * g + 2 * nRect g))).filter
      fun v => rowMapN g o v.1 = a).card =
      ((Finset.range (g * g + 2 * nRect g)).filter fun v => rowMapN g o v = a).card := by
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨v.2, hv⟩
    · intro v _ w _ h
      exact Fin.ext h
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      exact ⟨⟨n, hn.1⟩, by simp [hn.2], rfl⟩
  rw [← h2, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquiv (UZAmpWidth_σ g) ?_).symm
  intro v
  show _ ↔ rowMapN g o (UZAmpWidth_f g v) = a
  rw [UZAmpWidth_rowMap, Fin.ext_iff]

/-- The piece choice of the code `s` as a map into `Fin (mkPD hp).n`. -/
private def UZAmpWidth_ι {c₀ DP : ℕ} (tab : PTab) (g s : ℕ)
    (hp : PiecesProps c₀ DP tab.lam tab.N tab.Af tab.crf tab.ccf tab.frf tab.hrf tab.fcf tab.hcf) :
    Grid.Rect g → Fin (mkPD hp).n :=
  fun q => ⟨iotaU tab g s (rectIdx q), groupMap_lt _ _ _ _ hp.one_le_n (rectIdx_lt q)⟩

/-- The lines of the amplification frame are Part A's merged lines. -/
private theorem UZAmpWidth_main {c₀ DP : ℕ} (ks : List (ℕ × ℕ)) (K' g : ℕ) (tab : PTab)
    (s : ℕ) (fr : UFrame) (k : ℕ)
    (hp : PiecesProps c₀ DP tab.lam tab.N tab.Af tab.crf tab.ccf tab.frf tab.hrf tab.fcf tab.hcf)
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < gridD g (tbl (tableOf fr.K fr.d)) e)
    (A B : Fin g) :
    (ampFrame ((K', g) :: ks) tab s fr k).lineD A B =
      Fintype.card (((Grid.expGI hd (Grid.oS (mkPD hp) (UZAmpWidth_ι tab g s hp))
        (Grid.rS (gridD g (tbl (tableOf fr.K fr.d))) (mkPD hp) (UZAmpWidth_ι tab g s hp))
        UZAmpWidth_L0 UZAmpWidth_L0).merge
          (Grid.rowMap (Grid.oS (mkPD hp) (UZAmpWidth_ι tab g s hp)))).D s(A, B)) := by
  rw [UZAmpWidth_lineD_eq, UZAmpWidth_key g _ _ _ hd A B]
  have ho := oU_eq tab g s hp (UZAmpWidth_ι tab g s hp) (fun q => rfl)
  have hr : (fun q : Grid.Rect g => rU (tableOf fr.K fr.d) tab g s (rectIdx q)) =
      Grid.rS (gridD g (tbl (tableOf fr.K fr.d))) (mkPD hp) (UZAmpWidth_ι tab g s hp) :=
    funext (rU_eq (tableOf fr.K fr.d) tab g s hp (UZAmpWidth_ι tab g s hp) (fun q => rfl))
  rw [hr, ho]

private theorem UZAmpWidth_minmax {c₀ DP : ℕ} (ks : List (ℕ × ℕ)) (K' g : ℕ) (tab : PTab)
    (s : ℕ) (fr : UFrame) (k : ℕ)
    (hp : PiecesProps c₀ DP tab.lam tab.N tab.Af tab.crf tab.ccf tab.frf tab.hrf tab.fcf tab.hcf)
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < gridD g (tbl (tableOf fr.K fr.d)) e)
    (A B : Fin g) :
    (ampFrame ((K', g) :: ks) tab s fr k).lineD (min A.1 B.1) (max A.1 B.1) =
      Fintype.card (((Grid.expGI hd (Grid.oS (mkPD hp) (UZAmpWidth_ι tab g s hp))
        (Grid.rS (gridD g (tbl (tableOf fr.K fr.d))) (mkPD hp) (UZAmpWidth_ι tab g s hp))
        UZAmpWidth_L0 UZAmpWidth_L0).merge
          (Grid.rowMap (Grid.oS (mkPD hp) (UZAmpWidth_ι tab g s hp)))).D s(A, B)) := by
  rcases le_total A.1 B.1 with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact UZAmpWidth_main ks K' g tab s fr k hp hd A B
  · rw [min_eq_right h, max_eq_left h, UZAmpWidth_main ks K' g tab s fr k hp hd B A]
    exact UZAmpWidth_cardD _ _ Sym2.eq_swap

variable (c1 : ℕ) (fr : UFrame) (g K' : ℕ) (ks : List (ℕ × ℕ)) (tab : PTab) (s : ℕ) {c₀ DP : ℕ}
  (hg : 2 ≤ g) (hK : fr.K = g * g) (hlam : 1 ≤ tab.lam)
  (hpos : ∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b)
  (hle : ∀ a b, a < b → b < fr.K → fr.d a b ≤ 2 ^ tab.lam)
  (hp : PiecesProps c₀ DP tab.lam tab.N tab.Af tab.crf tab.ccf tab.frf tab.hrf tab.fcf tab.hcf)

include hg hK hlam hpos hle hp

theorem ampU_lineD_pos (k a b : ℕ) (hab : a < b) (hb : b < g) :
    1 ≤ (ampFrame ((K', g) :: ks) tab s fr k).lineD a b := by
  have hd := UZAmpWidth_hd fr.K fr.d g hK hpos
  have hdle := UZAmpWidth_hdle fr.K fr.d g tab.lam hK hle
  have hr1 := fun q => Grid.one_le_rS (mkPD hp) (UZAmpWidth_ι tab g s hp) hd q
  have hr4 := fun q => Grid.rS_le (mkPD hp) (UZAmpWidth_ι tab g s hp) hdle q
  have h := UZAmpWidth_main ks K' g tab s fr k hp hd ⟨a, by omega⟩ ⟨b, hb⟩
  refine le_of_le_of_eq ?_ h.symm
  refine Grid.one_le_card_lineD hd _ _ _ _ hr1 _ _ ?_
  intro h'
  have := congrArg Fin.val h'
  simp only at this
  omega

theorem ampU_R (k a b : ℕ) (ha : a < g) (hb : b < g) (hab : a ≠ b) :
    Real.logb 2 ((ampFrame ((K', g) :: ks) tab s fr k).lineD (min a b) (max a b)) ≤
      Pamp g tab.lam / g := by
  have hd := UZAmpWidth_hd fr.K fr.d g hK hpos
  have hdle := UZAmpWidth_hdle fr.K fr.d g tab.lam hK hle
  have hr1 := fun q => Grid.one_le_rS (mkPD hp) (UZAmpWidth_ι tab g s hp) hd q
  have hr4 := fun q => Grid.rS_le (mkPD hp) (UZAmpWidth_ι tab g s hp) hdle q
  have h := UZAmpWidth_minmax ks K' g tab s fr k hp hd ⟨a, ha⟩ ⟨b, hb⟩
  simp only at h
  rw [h]
  have hAB : (⟨a, ha⟩ : Fin g) ≠ ⟨b, hb⟩ := fun h' => hab (congrArg Fin.val h')
  refine (Grid.logb_card_lineD_le_two hd _ _ _ _ hdle hr1 hr4 _ _ hAB).trans ?_
  have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  unfold Pamp
  rw [le_div_iff₀ hgR]
  exact le_of_eq (by ring)

theorem ampU_P (k a : ℕ) (ha : a < g) :
    ∑ b ∈ (Finset.range g).erase a,
        Real.logb 2 ((ampFrame ((K', g) :: ks) tab s fr k).lineD (min a b) (max a b)) ≤
      Pamp g tab.lam := by
  have hd := UZAmpWidth_hd fr.K fr.d g hK hpos
  have hdle := UZAmpWidth_hdle fr.K fr.d g tab.lam hK hle
  have hr1 := fun q => Grid.one_le_rS (mkPD hp) (UZAmpWidth_ι tab g s hp) hd q
  have hr4 := fun q => Grid.rS_le (mkPD hp) (UZAmpWidth_ι tab g s hp) hdle q
  have hs := (UZAmpWidth_sum_erase g ⟨a, ha⟩ (fun b => Real.logb 2
    ((ampFrame ((K', g) :: ks) tab s fr k).lineD (min a b) (max a b)))).trans
    (Finset.sum_congr rfl fun b _ => congrArg (fun x : ℕ => Real.logb 2 (x : ℝ))
      (UZAmpWidth_minmax ks K' g tab s fr k hp hd ⟨a, ha⟩ b))
  refine le_of_eq_of_le hs ?_
  refine (Grid.sum_logb_card_lineD_le hd _ _ _ _ hdle hr1 hr4 _).trans ?_
  unfold Pamp
  have h3 : (0 : ℝ) ≤ (g : ℝ) ^ 3 * tab.lam := by positivity
  linarith

theorem ampU_W (k : ℕ) :
    ∑ a ∈ Finset.range g, ∑ b ∈ (Finset.range g).erase a,
        Real.logb 2 ((ampFrame ((K', g) :: ks) tab s fr k).lineD (min a b) (max a b)) ≤
      Wamp g tab.lam DP := by
  have hd := UZAmpWidth_hd fr.K fr.d g hK hpos
  have hdle := UZAmpWidth_hdle fr.K fr.d g tab.lam hK hle
  have hr1 := fun q => Grid.one_le_rS (mkPD hp) (UZAmpWidth_ι tab g s hp) hd q
  have hr4 := fun q => Grid.rS_le (mkPD hp) (UZAmpWidth_ι tab g s hp) hdle q
  rw [UZAmpWidth_sum_fin g (fun a b => Real.logb 2
    ((ampFrame ((K', g) :: ks) tab s fr k).lineD (min a b) (max a b)))]
  simp only [UZAmpWidth_minmax ks K' g tab s fr k hp hd]
  refine (Grid.sum_sum_logb_card_lineD_le hd _ _ _ _ hdle hr1).trans ?_
  have hS := Grid.sum_logb_rS_le (mkPD hp) (UZAmpWidth_ι tab g s hp) hd hdle
  have hcard := Grid.card_rect_le (g := g)
  have hlam0 : (0 : ℝ) ≤ tab.lam := Nat.cast_nonneg _
  have hDP : (0 : ℝ) ≤ DP := Nat.cast_nonneg DP
  have hlamR : (1 : ℝ) ≤ tab.lam := by exact_mod_cast hlam
  have hphi : 0 ≤ phi tab.lam := mul_nonneg (Real.sqrt_nonneg _)
    (Real.logb_nonneg (by norm_num) (by linarith))
  have hSnn : 0 ≤ Real.sqrt 2 * tab.lam + DP * phi tab.lam / 2 := by
    have := Real.sqrt_nonneg 2
    have := mul_nonneg hDP hphi
    nlinarith
  have hcS : (Fintype.card (Grid.Rect g) : ℝ) * (Real.sqrt 2 * tab.lam + DP * phi tab.lam / 2)
      ≤ (g : ℝ) ^ 4 / 4 * (Real.sqrt 2 * tab.lam + DP * phi tab.lam / 2) :=
    mul_le_mul_of_nonneg_right hcard hSnn
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hinv : (g : ℝ) ^ 4 / Real.sqrt 2 = (g : ℝ) ^ 4 / 2 * Real.sqrt 2 := by
    rw [div_eq_iff hs0.ne']
    nlinarith [hs2]
  unfold Wamp
  rw [hinv]
  nlinarith [hS, hcS]

theorem ampU_lineD_diag_le (k a : ℕ) (ha : a < g) :
    (ampFrame ((K', g) :: ks) tab s fr k).lineD a a ≤ 2 ^ (g ^ 3 * tab.lam) := by
  have hd := UZAmpWidth_hd fr.K fr.d g hK hpos
  have hdle := UZAmpWidth_hdle fr.K fr.d g tab.lam hK hle
  have hr1 := fun q => Grid.one_le_rS (mkPD hp) (UZAmpWidth_ι tab g s hp) hd q
  have hr4 := fun q => Grid.rS_le (mkPD hp) (UZAmpWidth_ι tab g s hp) hdle q
  have h := UZAmpWidth_main ks K' g tab s fr k hp hd ⟨a, ha⟩ ⟨a, ha⟩
  refine le_of_eq_of_le h ?_
  refine le_of_eq_of_le (Fintype.card_congr (Equiv.refl _)) ?_
  exact Grid.card_lineInner_le hd _ _ _ _ hdle _

theorem ampU_members_le (k a : ℕ) (ha : a < g) :
    (members (ampFrame ((K', g) :: ks) tab s fr k).bN (ampFrame ((K', g) :: ks) tab s fr k).mu
      a).length ≤ g + g ^ 3 := by
  rw [UZAmpWidth_members]
  exact UZAmpWidth_members_le g _ a ha

end RingCSP.Unif
