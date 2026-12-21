module

public import RingCSP.Alg.SizeComb
public import RingCSP.Alg.ExpBridge
public import RingCSP.Alg.CMergeZ
public import RingCSP.Rcsp.AmpSigma
public import RingCSP.Rcsp.GridWidths
public import RingCSP.Rcsp.GridInner
public import RingCSP.Rcsp.AmpDecomp
public import RingCSP.Alg.DecompOurs
public import RingCSP.Alg.NodeMean

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front

/-! ### Tables -/

private theorem SizeAmpLine_foldr_le (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem SizeAmpLine_le_foldr (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem SizeAmpLine_maxTable_le (N : ℕ) (d : ℕ → ℕ → ℕ) (M : ℕ)
    (hle : ∀ a b, a < N → b < N → d a b ≤ M) : maxTable (tableOf N d) ≤ M := by
  unfold maxTable tableOf
  apply SizeAmpLine_foldr_le
  intro x hx
  simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  apply SizeAmpLine_foldr_le
  intro y hy
  simp only [List.mem_map, List.mem_range] at hy
  obtain ⟨b, hb, rfl⟩ := hy
  exact hle a b ha hb

private theorem SizeAmpLine_tbl (N : ℕ) (d : ℕ → ℕ → ℕ) (a b : ℕ) (ha : a < N) (hb : b < N) :
    tbl (tableOf N d) a b = d a b := by
  simp [tbl, tableOf, ha, hb]

private theorem SizeAmpLine_le_maxTable (N : ℕ) (d : ℕ → ℕ → ℕ) (a b : ℕ) (ha : a < N)
    (hb : b < N) : d a b ≤ maxTable (tableOf N d) := by
  unfold maxTable tableOf
  refine le_trans ?_ (SizeAmpLine_le_foldr _ (((List.range N).map (d a)).foldr max 0) ?_)
  · exact SizeAmpLine_le_foldr _ _ (List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩)
  · simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
    exact ⟨a, ha, rfl⟩

private theorem SizeAmpLine_le_lamOf (N : ℕ) (d : ℕ → ℕ → ℕ) (a b : ℕ) (ha : a < N)
    (hb : b < N) : d a b ≤ 2 ^ lamOf (tableOf N d) := by
  refine (SizeAmpLine_le_maxTable N d a b ha hb).trans
    ((Nat.le_pow_clog (b := 2) (by norm_num) _).trans ?_)
  exact Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)

/-! ### The numbering of the expanded instance (copied from `ExpBridge`) -/

/-- The numbering of the vertices of the expanded instance. -/
private def SizeAmpLine_f (g : ℕ) : Grid.XV g → Fin (g * g + 2 * nRect g)
  | .inl a => ⟨(finProdFinEquiv a).val, by have := (finProdFinEquiv a).isLt; omega⟩
  | .inr (.inl q) => ⟨g * g + rectIdx q, by have := rectIdx_lt q; omega⟩
  | .inr (.inr q) => ⟨g * g + nRect g + rectIdx q, by have := rectIdx_lt q; omega⟩

private lemma SizeAmpLine_f_bij (g : ℕ) : Function.Bijective (SizeAmpLine_f g) := by
  constructor
  · intro u v h
    have h' := congrArg Fin.val h
    rcases u with a | q | q <;> rcases v with b | q' | q' <;> simp only [SizeAmpLine_f] at h'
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
      simp [SizeAmpLine_f]
      exact Nat.mod_add_div _ _
    · by_cases h2 : k.val < g * g + nRect g
      · obtain ⟨q, hq⟩ := rectIdx_surj (g := g) (k.val - g * g) (by omega)
        exact ⟨.inr (.inl q), Fin.ext (by simp only [SizeAmpLine_f]; omega)⟩
      · obtain ⟨q, hq⟩ := rectIdx_surj (g := g) (k.val - g * g - nRect g) (by omega)
        exact ⟨.inr (.inr q), Fin.ext (by simp only [SizeAmpLine_f]; omega)⟩

private lemma SizeAmpLine_div {g : ℕ} (a : Grid.Cell g) :
    (finProdFinEquiv a).val / g = a.1.val ∧ (finProdFinEquiv a).val % g = a.2.val := by
  have hg : 0 < g := by have := a.1.isLt; omega
  rw [finProdFinEquiv_apply_val]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt a.2.isLt, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2.isLt]

private lemma SizeAmpLine_aligned {g : ℕ} (a b : Grid.Cell g) :
    alignedN g (finProdFinEquiv a) (finProdFinEquiv b) ↔ Grid.AlignedE s(a, b) := by
  obtain ⟨ha1, ha2⟩ := SizeAmpLine_div a
  obtain ⟨hb1, hb2⟩ := SizeAmpLine_div b
  simp only [alignedN, Grid.AlignedE, Sym2.map_mk, Sym2.mk_isDiag_iff, ha1, ha2, hb1, hb2,
    Fin.val_inj, ne_eq, EmbeddingLike.apply_eq_iff_eq]

private lemma SizeAmpLine_dc {g : ℕ} (dN : ℕ → ℕ → ℕ) (a b : Grid.Cell g) :
    dcN dN (finProdFinEquiv a) (finProdFinEquiv b) = gridD g dN s(a, b) := rfl

private lemma SizeAmpLine_lk (o : Bool) : lkN o = (Grid.lk o).val := by cases o <;> rfl
private lemma SizeAmpLine_rk (o : Bool) : rkN o = (Grid.rk o).val := by cases o <;> rfl

private lemma SizeAmpLine_cellL {g : ℕ} (dN : ℕ → ℕ → ℕ) (o : Bool) (q : Grid.Rect g)
    (a : Grid.Cell g) :
    cellLN g dN o (rectIdx q) (finProdFinEquiv a) = Grid.cellL (gridD g dN) o q a := by
  have h0 : cornerN g (rectIdx q) 0 = (finProdFinEquiv (q.corner 0)).val := cornerN_rectIdx q 0
  have h1 : cornerN g (rectIdx q) (lkN o) = (finProdFinEquiv (q.corner (Grid.lk o))).val := by
    rw [SizeAmpLine_lk]; exact cornerN_rectIdx q _
  simp only [cellLN, Grid.cellL, h0, h1, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq,
    d1N_rectIdx, d2N_rectIdx]

private lemma SizeAmpLine_cellR {g : ℕ} (dN : ℕ → ℕ → ℕ) (o : Bool) (q : Grid.Rect g)
    (a : Grid.Cell g) :
    cellRN g dN o (rectIdx q) (finProdFinEquiv a) = Grid.cellR (gridD g dN) o q a := by
  have h0 : cornerN g (rectIdx q) 3 = (finProdFinEquiv (q.corner 3)).val := cornerN_rectIdx q 3
  have h1 : cornerN g (rectIdx q) (rkN o) = (finProdFinEquiv (q.corner (Grid.rk o))).val := by
    rw [SizeAmpLine_rk]; exact cornerN_rectIdx q _
  simp only [cellRN, Grid.cellR, h0, h1, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq,
    d1N_rectIdx, d2N_rectIdx]

private lemma SizeAmpLine_xsz {g : ℕ} (dN : ℕ → ℕ → ℕ) (o : Bool) (r : ℕ → ℕ) (u v : Grid.XV g) :
    xszN g dN o r (SizeAmpLine_f g u) (SizeAmpLine_f g v) =
      Grid.xsz (gridD g dN) o (fun q => r (rectIdx q)) u v := by
  rcases u with a | q | q <;> rcases v with b | q' | q'
  · have ha := (finProdFinEquiv a).isLt
    have hb := (finProdFinEquiv b).isLt
    simp only [SizeAmpLine_f, xszN, ha, hb, ite_true, Grid.xsz, SizeAmpLine_aligned, SizeAmpLine_dc]
  · have ha := (finProdFinEquiv a).isLt
    have hq := rectIdx_lt q'
    simp only [SizeAmpLine_f, xszN, ha, ite_true, Grid.xsz,
      show ¬ (g * g + rectIdx q' < g * g) by omega,
      show g * g + rectIdx q' < g * g + nRect g by omega, ite_false, Nat.add_sub_cancel_left]
    exact SizeAmpLine_cellL dN o q' a
  · have ha := (finProdFinEquiv a).isLt
    have hq := rectIdx_lt q'
    simp only [SizeAmpLine_f, xszN, ha, ite_true, Grid.xsz,
      show ¬ (g * g + nRect g + rectIdx q' < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g + nRect g) by omega, ite_false,
      show g * g + nRect g + rectIdx q' - g * g - nRect g = rectIdx q' by omega]
    exact SizeAmpLine_cellR dN o q' a
  · have hb := (finProdFinEquiv b).isLt
    have hq := rectIdx_lt q
    simp only [SizeAmpLine_f, xszN, hb, ite_true, Grid.xsz,
      show ¬ (g * g + rectIdx q < g * g) by omega,
      show g * g + rectIdx q < g * g + nRect g by omega, ite_false, Nat.add_sub_cancel_left]
    exact SizeAmpLine_cellL dN o q b
  · have hq := rectIdx_lt q
    have hq' := rectIdx_lt q'
    simp only [SizeAmpLine_f, xszN, Grid.xsz,
      show ¬ (g * g + rectIdx q < g * g) by omega,
      show g * g + rectIdx q < g * g + nRect g by omega,
      show ¬ (g * g + rectIdx q' < g * g) by omega,
      show g * g + rectIdx q' < g * g + nRect g by omega, ite_true, ite_false]
  · have hq := rectIdx_lt q
    have hq' := rectIdx_lt q'
    simp only [SizeAmpLine_f, xszN, Grid.xsz,
      show ¬ (g * g + rectIdx q < g * g) by omega,
      show g * g + rectIdx q < g * g + nRect g by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g + nRect g) by omega, ite_true, ite_false,
      show g * g + nRect g + rectIdx q' - g * g - nRect g = rectIdx q' by omega,
      Nat.add_sub_cancel_left, (rectIdx_injective g).eq_iff]
  · have hb := (finProdFinEquiv b).isLt
    have hq := rectIdx_lt q
    simp only [SizeAmpLine_f, xszN, hb, ite_true, Grid.xsz,
      show ¬ (g * g + nRect g + rectIdx q < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q < g * g + nRect g) by omega, ite_false,
      show g * g + nRect g + rectIdx q - g * g - nRect g = rectIdx q by omega]
    exact SizeAmpLine_cellR dN o q b
  · have hq := rectIdx_lt q
    have hq' := rectIdx_lt q'
    simp only [SizeAmpLine_f, xszN, Grid.xsz,
      show ¬ (g * g + rectIdx q' < g * g) by omega,
      show g * g + rectIdx q' < g * g + nRect g by omega,
      show ¬ (g * g + nRect g + rectIdx q < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q < g * g + nRect g) by omega, ite_true, ite_false,
      show g * g + nRect g + rectIdx q - g * g - nRect g = rectIdx q by omega,
      Nat.add_sub_cancel_left, (rectIdx_injective g).eq_iff]
  · have hq := rectIdx_lt q
    have hq' := rectIdx_lt q'
    simp only [SizeAmpLine_f, xszN, Grid.xsz,
      show ¬ (g * g + nRect g + rectIdx q < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q < g * g + nRect g) by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g + nRect g) by omega, ite_false]

private lemma SizeAmpLine_rowMap {g : ℕ} (o : Bool) (v : Grid.XV g) :
    rowMapN g o (SizeAmpLine_f g v) = (Grid.rowMap o v).val := by
  rcases v with a | q | q
  · have ha := (finProdFinEquiv a).isLt
    obtain ⟨h1, h2⟩ := SizeAmpLine_div a
    simp only [SizeAmpLine_f, rowMapN, ha, ite_true, Grid.rowMap, Grid.lineOf, h1, h2]
    cases o <;> rfl
  · have hq := rectIdx_lt q
    simp only [SizeAmpLine_f, rowMapN, show ¬ (g * g + rectIdx q < g * g) by omega,
      show g * g + rectIdx q < g * g + nRect g by omega, ite_true, ite_false,
      Nat.add_sub_cancel_left, rectAt_rectIdx, Grid.rowMap]
    cases o <;> rfl
  · have hq := rectIdx_lt q
    simp only [SizeAmpLine_f, rowMapN, show ¬ (g * g + nRect g + rectIdx q < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q < g * g + nRect g) by omega, ite_false,
      show g * g + nRect g + rectIdx q - g * g - nRect g = rectIdx q by omega,
      rectAt_rectIdx, Grid.rowMap]
    cases o <;> rfl

private noncomputable def SizeAmpLine_σ (g : ℕ) : Grid.XV g ≃ Fin (g * g + 2 * nRect g) :=
  Equiv.ofBijective _ (SizeAmpLine_f_bij g)

/-! ### Relabelling merged domain sizes -/

private theorem SizeAmpLine_prod_relabel {O O' : Type} (G : GI O) (H : GI O') {κ : Type}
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
private def SizeAmpLine_L0 {g : ℕ} : Grid.Rect g → ℕ → ℕ → ℕ → ℤ := fun _ _ _ _ => 0

/-- Part A's ranks for the piece choice `s.testBit`. -/
private abbrev SizeAmpLine_r (T : List (List ℕ)) (s : ℕ) (g : ℕ) : Grid.Rect g → ℕ :=
  fun q => Grid.rnk (gridD g (tbl T)) (lamOf T) (fun q : Grid.Rect g => s.testBit (rectIdx q)) q

private theorem SizeAmpLine_key (T : List (List ℕ)) (s K : ℕ) (pi : List ℕ)
    (hd : ∀ e : Sym2 (Grid.Cell pi.length), ¬ e.IsDiag → 0 < gridD pi.length (tbl T) e)
    (A B : Fin pi.length) :
    (Frame.amp T s K pi).lineD A B =
      Fintype.card (((Grid.expGI hd (orientN pi.length s.testBit) (SizeAmpLine_r T s pi.length)
        SizeAmpLine_L0 SizeAmpLine_L0).merge
          (Grid.rowMap (orientN pi.length s.testBit))).D s(A, B)) := by
  let B0 : CG ℤ := (Frame.amp T s K pi).baseCG (fun _ _ => 0)
  have hμ : ∀ a < B0.N, (Frame.amp T s K pi).mu a < pi.length :=
    fun a ha => rowMapN_lt _ _ a ha
  have h1 : (Frame.amp T s K pi).lineD A B =
      (cmerge B0 pi.length (Frame.amp T s K pi).mu).d A B := rfl
  rw [h1, CG.cmerge_d_card B0 _ _ hμ A B]
  refine (GI.card_merge_D _ _ _).trans (Eq.trans ?_ (GI.card_merge_D _ _ _).symm)
  refine SizeAmpLine_prod_relabel _ _ _ _ (SizeAmpLine_σ pi.length) ?_ ?_ _
  · intro v
    apply Fin.ext
    exact SizeAmpLine_rowMap _ v
  · have hx : ∀ u v : Grid.XV pi.length,
        xszN pi.length (tbl T) (orientN pi.length s.testBit)
          (rnkN pi.length (tbl T) (lamOf T) s.testBit (orientN pi.length s.testBit))
          (SizeAmpLine_f pi.length u) (SizeAmpLine_f pi.length v) =
        Grid.xsz (gridD pi.length (tbl T)) (orientN pi.length s.testBit)
          (SizeAmpLine_r T s pi.length) u v := by
      intro u v
      rw [SizeAmpLine_xsz]
      congr 1
      funext q
      exact rnkN_eq_rnk _ _ _ _ q
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      show Fintype.card (Fin (toSym2 _ B0.d (Sym2.map (SizeAmpLine_σ pi.length) s(u, v)))) =
        Fintype.card (Fin (Grid.xd _ _ _ s(u, v)))
      rw [Fintype.card_fin, Fintype.card_fin]
      show xszN pi.length (tbl T) (orientN pi.length s.testBit)
          (rnkN pi.length (tbl T) (lamOf T) s.testBit (orientN pi.length s.testBit))
          (min ((SizeAmpLine_f pi.length u) : ℕ) (SizeAmpLine_f pi.length v))
          (max ((SizeAmpLine_f pi.length u) : ℕ) (SizeAmpLine_f pi.length v)) =
        Grid.xsz (gridD pi.length (tbl T)) (orientN pi.length s.testBit)
          (SizeAmpLine_r T s pi.length) u v
      rcases le_total ((SizeAmpLine_f pi.length u) : ℕ) (SizeAmpLine_f pi.length v) with h | h
      · rw [min_eq_left h, max_eq_right h]
        exact hx u v
      · rw [min_eq_right h, max_eq_left h]
        exact (hx v u).trans (Grid.xsz_comm _ _ _ (v : Grid.XV pi.length) u)

/-! ### Hypotheses of Part A for the frame's grid -/

private theorem SizeAmpLine_hd (d : ℕ → ℕ → ℕ) (g : ℕ)
    (hpos : ∀ a b, a < b → b < g * g → 1 ≤ d a b) :
    ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < gridD g (tbl (tableOf (g * g) d)) e := by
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
    rw [SizeAmpLine_tbl _ _ _ _ (lt_of_le_of_lt (min_le_left _ _) h1) (max_lt h1 h2)]
    exact hpos _ _ (min_lt_max.2 hne) (max_lt h1 h2)

private theorem SizeAmpLine_hdle (d : ℕ → ℕ → ℕ) (g L : ℕ)
    (hle : ∀ a b, a < g * g → b < g * g → d a b ≤ 2 ^ L) :
    ∀ E : Sym2 (Grid.Cell g), ¬ E.IsDiag → gridD g (tbl (tableOf (g * g) d)) E ≤ 2 ^ L := by
  intro e _
  induction e using Sym2.ind with
  | _ x y =>
    have h1 := (finProdFinEquiv x).isLt
    have h2 := (finProdFinEquiv y).isLt
    show tbl (tableOf (g * g) d) (min (finProdFinEquiv x).val (finProdFinEquiv y).val)
      (max (finProdFinEquiv x).val (finProdFinEquiv y).val) ≤ 2 ^ L
    rw [SizeAmpLine_tbl _ _ _ _ (lt_of_le_of_lt (min_le_left _ _) h1) (max_lt h1 h2)]
    exact hle _ _ (lt_of_le_of_lt (min_le_left _ _) h1) (max_lt h1 h2)

private theorem SizeAmpLine_cardD {O : Type} (G : GI O) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : G.ι → κ) {E E' : Sym2 κ} (h : E = E') :
    Fintype.card ((G.merge π).D E) = Fintype.card ((G.merge π).D E') := by
  subst h; rfl

private theorem SizeAmpLine_minmax (T : List (List ℕ)) (s K : ℕ) (pi : List ℕ)
    (hd : ∀ e : Sym2 (Grid.Cell pi.length), ¬ e.IsDiag → 0 < gridD pi.length (tbl T) e)
    (A B : Fin pi.length) :
    (Frame.amp T s K pi).lineD (min A.1 B.1) (max A.1 B.1) =
      Fintype.card (((Grid.expGI hd (orientN pi.length s.testBit) (SizeAmpLine_r T s pi.length)
        SizeAmpLine_L0 SizeAmpLine_L0).merge
          (Grid.rowMap (orientN pi.length s.testBit))).D s(A, B)) := by
  rcases le_total A.1 B.1 with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact SizeAmpLine_key T s K pi hd A B
  · rw [min_eq_right h, max_eq_left h, SizeAmpLine_key T s K pi hd B A]
    exact SizeAmpLine_cardD _ _ Sym2.eq_swap

private theorem SizeAmpLine_sum_erase (g : ℕ) (a : Fin g) (f : ℕ → ℝ) :
    ∑ b ∈ (Finset.range g).erase a.1, f b = ∑ b ∈ Finset.univ.erase a, f b.1 := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_range.2 a.2),
    Finset.sum_erase_eq_sub (Finset.mem_univ a), Finset.sum_range]

private theorem SizeAmpLine_sum_fin (g : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ Finset.range g, ∑ b ∈ (Finset.range g).erase a, f a b =
      ∑ a : Fin g, ∑ b ∈ Finset.univ.erase a, f a.1 b.1 := by
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun a _ => SizeAmpLine_sum_erase g a (f a)

private theorem SizeAmpLine_rho_nonneg : (0 : ℝ) ≤ rho := by
  unfold rho
  have := Real.logb_nonneg (b := 2) (x := 12) (by norm_num) (by norm_num)
  positivity

/-- `λ` of a table whose entries are `≤ 2^λ`. -/
theorem amp_lamOf_le (N : ℕ) (d : ℕ → ℕ → ℕ) (lam : ℕ) (hlam : 1 ≤ lam)
    (hle : ∀ a b, a < N → b < N → d a b ≤ 2 ^ lam) : lamOf (tableOf N d) ≤ lam := by
  unfold lamOf
  refine max_le hlam ?_
  exact Nat.clog_le_of_le_pow (SizeAmpLine_maxTable_le N d _ hle)

section AmpFrame

variable (d : ℕ → ℕ → ℕ) (s K : ℕ) (pi : List ℕ) (lam : ℕ)

theorem amp_lineD_pos (hlam : 1 ≤ lam)
    (hpos : ∀ a b, a < b → b < pi.length * pi.length → 1 ≤ d a b)
    (a b : ℕ) (hab : a < b) (hb : b < pi.length) :
    1 ≤ (Frame.amp (tableOf (pi.length * pi.length) d) s K pi).lineD a b := by
  have hd := SizeAmpLine_hd d pi.length hpos
  have hL1 : 1 ≤ lamOf (tableOf (pi.length * pi.length) d) := le_max_left _ _
  have hk := SizeAmpLine_key (tableOf (pi.length * pi.length) d) s K pi hd ⟨a, by omega⟩ ⟨b, hb⟩
  refine le_of_le_of_eq ?_ hk.symm
  refine Grid.one_le_card_lineD hd _ _ _ _ (fun q => Grid.one_le_rnk _ hd hL1 _ q) _ _ ?_
  intro h
  have := congrArg Fin.val h
  simp only at this
  omega

theorem amp_W (hlam : 1 ≤ lam)
    (hpos : ∀ a b, a < b → b < pi.length * pi.length → 1 ≤ d a b)
    (hle : ∀ a b, a < pi.length * pi.length → b < pi.length * pi.length → d a b ≤ 2 ^ lam) :
    ∑ a ∈ Finset.range pi.length, ∑ b ∈ (Finset.range pi.length).erase a,
        Real.logb 2 ((Frame.amp (tableOf (pi.length * pi.length) d) s K pi).lineD
          (min a b) (max a b)) ≤
      (rho * (pi.length : ℝ) ^ 4 + (pi.length : ℝ) ^ 3) * lam := by
  have hd := SizeAmpLine_hd d pi.length hpos
  have hL1 : 1 ≤ lamOf (tableOf (pi.length * pi.length) d) := le_max_left _ _
  have hLm : lamOf (tableOf (pi.length * pi.length) d) ≤ lam :=
    amp_lamOf_le _ d lam hlam hle
  have hdleT := SizeAmpLine_hdle d pi.length _
    (fun a b ha hb => SizeAmpLine_le_lamOf _ d a b ha hb)
  rw [SizeAmpLine_sum_fin pi.length (fun a b => Real.logb 2
    ((Frame.amp (tableOf (pi.length * pi.length) d) s K pi).lineD (min a b) (max a b)))]
  simp only [SizeAmpLine_minmax _ s K pi hd]
  refine (Grid.sum_merge_logb_le hd _ _ _ _ hdleT
    (fun q => Grid.one_le_rnk _ hd hL1 _ q)
    (fun q => (fun q : Grid.Rect pi.length => s.testBit (rectIdx q)) q =
      Grid.orient (fun q : Grid.Rect pi.length => s.testBit (rectIdx q)))
    (fun q => Grid.rnk_le _ hdleT _ q)
    (fun q hq => Grid.rnk_le_of_eq _ _ q hq)
    (Grid.card_le_two_mul_orient _)).trans ?_
  have h0 : (0 : ℝ) ≤ rho * (pi.length : ℝ) ^ 4 + (pi.length : ℝ) ^ 3 := by
    have := SizeAmpLine_rho_nonneg
    positivity
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hLm) h0

theorem amp_P (hlam : 1 ≤ lam)
    (hpos : ∀ a b, a < b → b < pi.length * pi.length → 1 ≤ d a b)
    (hle : ∀ a b, a < pi.length * pi.length → b < pi.length * pi.length → d a b ≤ 2 ^ lam)
    (a : ℕ) (ha : a < pi.length) :
    ∑ b ∈ (Finset.range pi.length).erase a,
        Real.logb 2 ((Frame.amp (tableOf (pi.length * pi.length) d) s K pi).lineD
          (min a b) (max a b)) ≤
      (pi.length : ℝ) ^ 3 * lam := by
  have hd := SizeAmpLine_hd d pi.length hpos
  have hL1 : 1 ≤ lamOf (tableOf (pi.length * pi.length) d) := le_max_left _ _
  have hLm : lamOf (tableOf (pi.length * pi.length) d) ≤ lam :=
    amp_lamOf_le _ d lam hlam hle
  have hdleT := SizeAmpLine_hdle d pi.length _
    (fun a b ha hb => SizeAmpLine_le_lamOf _ d a b ha hb)
  have hs := (SizeAmpLine_sum_erase pi.length ⟨a, ha⟩ (fun b => Real.logb 2
    ((Frame.amp (tableOf (pi.length * pi.length) d) s K pi).lineD (min a b) (max a b)))).trans
    (Finset.sum_congr rfl fun b _ => congrArg (fun x : ℕ => Real.logb 2 (x : ℝ))
      (SizeAmpLine_minmax _ s K pi hd ⟨a, ha⟩ b))
  refine le_of_eq_of_le hs ?_
  refine (Grid.sum_logb_card_lineD_le hd _ _ _ _ hdleT
    (fun q => Grid.one_le_rnk _ hd hL1 _ q) (fun q => Grid.rnk_le _ hdleT _ q) _).trans ?_
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hLm) (by positivity)

theorem amp_lineD_diag_le (hlam : 1 ≤ lam)
    (hpos : ∀ a b, a < b → b < pi.length * pi.length → 1 ≤ d a b)
    (hle : ∀ a b, a < pi.length * pi.length → b < pi.length * pi.length → d a b ≤ 2 ^ lam)
    (a : ℕ) (ha : a < pi.length) :
    (Frame.amp (tableOf (pi.length * pi.length) d) s K pi).lineD a a ≤
      2 ^ (pi.length ^ 3 * lam) := by
  have hd := SizeAmpLine_hd d pi.length hpos
  have hLm : lamOf (tableOf (pi.length * pi.length) d) ≤ lam :=
    amp_lamOf_le _ d lam hlam hle
  have hdleT := SizeAmpLine_hdle d pi.length _
    (fun a b ha hb => SizeAmpLine_le_lamOf _ d a b ha hb)
  have hk := SizeAmpLine_key (tableOf (pi.length * pi.length) d) s K pi hd ⟨a, ha⟩ ⟨a, ha⟩
  refine le_of_eq_of_le hk ?_
  refine le_of_eq_of_le (Fintype.card_congr (Equiv.refl _)) ?_
  refine (Grid.card_lineInner_le hd _ _ _ _ hdleT _).trans ?_
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hLm)

theorem amp_members_le (a : ℕ) (ha : a < pi.length) :
    (members (Frame.amp (tableOf (pi.length * pi.length) d) s K pi).bN
      (Frame.amp (tableOf (pi.length * pi.length) d) s K pi).mu a).length ≤
      pi.length + pi.length ^ 3 := by
  refine le_of_eq_of_le ?_ (Grid.card_lineClass_le (orientN pi.length s.testBit) ⟨a, ha⟩)
  have h1 : (members (Frame.amp (tableOf (pi.length * pi.length) d) s K pi).bN
      (Frame.amp (tableOf (pi.length * pi.length) d) s K pi).mu a).length =
      ((Finset.range (pi.length * pi.length + 2 * nRect pi.length)).filter
        fun v => rowMapN pi.length (orientN pi.length s.testBit) v = a).card := rfl
  rw [h1]
  have h2 : ((Finset.univ : Finset (Fin (pi.length * pi.length + 2 * nRect pi.length))).filter
      fun v => rowMapN pi.length (orientN pi.length s.testBit) v.1 = a).card =
      ((Finset.range (pi.length * pi.length + 2 * nRect pi.length)).filter
        fun v => rowMapN pi.length (orientN pi.length s.testBit) v = a).card := by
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
  refine Fintype.card_congr (Equiv.subtypeEquiv (SizeAmpLine_σ pi.length) ?_).symm
  intro v
  show _ ↔ rowMapN pi.length (orientN pi.length s.testBit) (SizeAmpLine_f pi.length v) = a
  rw [SizeAmpLine_rowMap, Fin.ext_iff]

/-- A line of an amplification frame has size `≤ (t + 2)·tRow g λ`. -/
theorem amp_lineSum_le (hlam : 1 ≤ lam)
    (hpos : ∀ a b, a < b → b < pi.length * pi.length → 1 ≤ d a b)
    (hle : ∀ a b, a < pi.length * pi.length → b < pi.length * pi.length → d a b ≤ 2 ^ lam)
    (ctx : Ctx) (t : ℕ)
    (ht : ∀ A z, A < pi.length * pi.length → tsz (Node.oracleNode ctx A z) ≤ t)
    (a : ℕ) (ha : a < pi.length) (w : List ℕ) :
    tsz (Node.lineSum (Frame.amp (tableOf (pi.length * pi.length) d) s K pi) ctx a w) ≤
      (t + 2) * Grid.tRow pi.length lam := by
  have h1 := tsz_lineSum_le (Frame.amp (tableOf (pi.length * pi.length) d) s K pi) ctx a w
    (max t 1) (fun v w' _ => tsz_vertexNode_amp _ s K pi ctx v w' t ht)
  have hX := amp_lineD_diag_le d s K pi lam hlam hpos hle a ha
  have hm := amp_members_le d s K pi a ha
  refine h1.trans ?_
  unfold Grid.tRow
  set X := (Frame.amp (tableOf (pi.length * pi.length) d) s K pi).lineD a a
  set m := (members (Frame.amp (tableOf (pi.length * pi.length) d) s K pi).bN
    (Frame.amp (tableOf (pi.length * pi.length) d) s K pi).mu a).length
  set P := 2 ^ (pi.length ^ 3 * lam)
  set m' := pi.length + pi.length ^ 3
  have hM : max t 1 ≤ t + 1 := max_le (by omega) (by omega)
  have h2 : X * (1 + m * max t 1) ≤ P * (1 + m' * (t + 1)) :=
    Nat.mul_le_mul hX (Nat.add_le_add_left (Nat.mul_le_mul hm hM) 1)
  have h3 : m' * (t + 1) ≤ (t + 2) * (m' * (3 * lam + 8)) := by
    have : t + 1 ≤ (t + 2) * (3 * lam + 8) := by nlinarith
    calc m' * (t + 1) ≤ m' * ((t + 2) * (3 * lam + 8)) := Nat.mul_le_mul_left _ this
      _ = (t + 2) * (m' * (3 * lam + 8)) := by ring
  have h4 : P * (1 + m' * (t + 1)) ≤ (t + 2) * (P * (m' * (3 * lam + 8) + 2)) := by
    calc P * (1 + m' * (t + 1)) ≤ P * (1 + (t + 2) * (m' * (3 * lam + 8))) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left h3 1)
      _ ≤ P * ((t + 2) * (m' * (3 * lam + 8) + 2)) := by
          apply Nat.mul_le_mul_left
          nlinarith
      _ = (t + 2) * (P * (m' * (3 * lam + 8) + 2)) := by ring
  nlinarith

end AmpFrame

end RingCSP.Alg
