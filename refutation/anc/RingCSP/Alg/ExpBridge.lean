module

public import RingCSP.Alg.GIRelabel
public import RingCSP.Alg.RectList
public import RingCSP.Rcsp.AmpRelabel

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp

variable {R : Type} [CommRing R]

/-- The numbering of the vertices of the expanded instance. -/
private def ExpBridge_f (g : ℕ) : Grid.XV g → Fin (g * g + 2 * nRect g)
  | .inl a => ⟨(finProdFinEquiv a).val, by have := (finProdFinEquiv a).isLt; omega⟩
  | .inr (.inl q) => ⟨g * g + rectIdx q, by have := rectIdx_lt q; omega⟩
  | .inr (.inr q) => ⟨g * g + nRect g + rectIdx q, by have := rectIdx_lt q; omega⟩

private lemma ExpBridge_f_bij (g : ℕ) : Function.Bijective (ExpBridge_f g) := by
  constructor
  · intro u v h
    have h' := congrArg Fin.val h
    rcases u with a | q | q <;> rcases v with b | q' | q' <;> simp only [ExpBridge_f] at h'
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
      simp [ExpBridge_f]
      exact Nat.mod_add_div _ _
    · by_cases h2 : k.val < g * g + nRect g
      · obtain ⟨q, hq⟩ := rectIdx_surj (g := g) (k.val - g * g) (by omega)
        exact ⟨.inr (.inl q), Fin.ext (by simp only [ExpBridge_f]; omega)⟩
      · obtain ⟨q, hq⟩ := rectIdx_surj (g := g) (k.val - g * g - nRect g) (by omega)
        exact ⟨.inr (.inr q), Fin.ext (by simp only [ExpBridge_f]; omega)⟩

private lemma ExpBridge_div {g : ℕ} (a : Grid.Cell g) :
    (finProdFinEquiv a).val / g = a.1.val ∧ (finProdFinEquiv a).val % g = a.2.val := by
  have hg : 0 < g := by have := a.1.isLt; omega
  rw [finProdFinEquiv_apply_val]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt a.2.isLt, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2.isLt]

private lemma ExpBridge_aligned {g : ℕ} (a b : Grid.Cell g) :
    alignedN g (finProdFinEquiv a) (finProdFinEquiv b) ↔ Grid.AlignedE s(a, b) := by
  obtain ⟨ha1, ha2⟩ := ExpBridge_div a
  obtain ⟨hb1, hb2⟩ := ExpBridge_div b
  simp only [alignedN, Grid.AlignedE, Sym2.map_mk, Sym2.mk_isDiag_iff, ha1, ha2, hb1, hb2,
    Fin.val_inj, ne_eq, EmbeddingLike.apply_eq_iff_eq]

private lemma ExpBridge_dc {g : ℕ} (dN : ℕ → ℕ → ℕ) (a b : Grid.Cell g) :
    dcN dN (finProdFinEquiv a) (finProdFinEquiv b) = gridD g dN s(a, b) := rfl

private lemma ExpBridge_lk (o : Bool) : lkN o = (Grid.lk o).val := by cases o <;> rfl
private lemma ExpBridge_rk (o : Bool) : rkN o = (Grid.rk o).val := by cases o <;> rfl

private lemma ExpBridge_cellL {g : ℕ} (dN : ℕ → ℕ → ℕ) (o : Bool) (q : Grid.Rect g)
    (a : Grid.Cell g) :
    cellLN g dN o (rectIdx q) (finProdFinEquiv a) = Grid.cellL (gridD g dN) o q a := by
  have h0 : cornerN g (rectIdx q) 0 = (finProdFinEquiv (q.corner 0)).val := cornerN_rectIdx q 0
  have h1 : cornerN g (rectIdx q) (lkN o) = (finProdFinEquiv (q.corner (Grid.lk o))).val := by
    rw [ExpBridge_lk]; exact cornerN_rectIdx q _
  simp only [cellLN, Grid.cellL, h0, h1, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq,
    d1N_rectIdx, d2N_rectIdx]

private lemma ExpBridge_cellR {g : ℕ} (dN : ℕ → ℕ → ℕ) (o : Bool) (q : Grid.Rect g)
    (a : Grid.Cell g) :
    cellRN g dN o (rectIdx q) (finProdFinEquiv a) = Grid.cellR (gridD g dN) o q a := by
  have h0 : cornerN g (rectIdx q) 3 = (finProdFinEquiv (q.corner 3)).val := cornerN_rectIdx q 3
  have h1 : cornerN g (rectIdx q) (rkN o) = (finProdFinEquiv (q.corner (Grid.rk o))).val := by
    rw [ExpBridge_rk]; exact cornerN_rectIdx q _
  simp only [cellRN, Grid.cellR, h0, h1, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq,
    d1N_rectIdx, d2N_rectIdx]

private lemma ExpBridge_rectOf {g : ℕ} (a b : Grid.Cell g) (h1 : a.1 ≠ b.1) (h2 : a.2 ≠ b.2) :
    rectOfN g (finProdFinEquiv a) (finProdFinEquiv b) = rectIdx (Grid.rectOf a b h1 h2) := by
  obtain ⟨ha1, ha2⟩ := ExpBridge_div a
  obtain ⟨hb1, hb2⟩ := ExpBridge_div b
  simp only [rectOfN, rectIdx, Grid.rectOf, Grid.Rect.i, Grid.Rect.i', Grid.Rect.j, Grid.Rect.j',
    ha1, ha2, hb1, hb2, Fin.val_min, Fin.val_max]

private lemma ExpBridge_cornerIdx {g : ℕ} (q : Grid.Rect g) (a : Grid.Cell g) :
    cornerIdxN g (rectIdx q) (finProdFinEquiv a) = (Grid.cornerIdx q a).val := by
  obtain ⟨ha1, ha2⟩ := ExpBridge_div a
  simp only [cornerIdxN, rectAt_rectIdx, ha1, ha2, Grid.cornerIdx, Fin.val_inj]
  split_ifs <;> rfl

private lemma ExpBridge_xsz {g : ℕ} (dN : ℕ → ℕ → ℕ) (o : Bool) (r : ℕ → ℕ) (u v : Grid.XV g) :
    xszN g dN o r (ExpBridge_f g u) (ExpBridge_f g v) =
      Grid.xsz (gridD g dN) o (fun q => r (rectIdx q)) u v := by
  rcases u with a | q | q <;> rcases v with b | q' | q'
  · have ha := (finProdFinEquiv a).isLt
    have hb := (finProdFinEquiv b).isLt
    simp only [ExpBridge_f, xszN, ha, hb, ite_true, Grid.xsz, ExpBridge_aligned, ExpBridge_dc]
  · have ha := (finProdFinEquiv a).isLt
    have hq := rectIdx_lt q'
    simp only [ExpBridge_f, xszN, ha, ite_true, Grid.xsz,
      show ¬ (g * g + rectIdx q' < g * g) by omega,
      show g * g + rectIdx q' < g * g + nRect g by omega, ite_false, Nat.add_sub_cancel_left]
    exact ExpBridge_cellL dN o q' a
  · have ha := (finProdFinEquiv a).isLt
    have hq := rectIdx_lt q'
    simp only [ExpBridge_f, xszN, ha, ite_true, Grid.xsz,
      show ¬ (g * g + nRect g + rectIdx q' < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g + nRect g) by omega, ite_false,
      show g * g + nRect g + rectIdx q' - g * g - nRect g = rectIdx q' by omega]
    exact ExpBridge_cellR dN o q' a
  · have hb := (finProdFinEquiv b).isLt
    have hq := rectIdx_lt q
    simp only [ExpBridge_f, xszN, hb, ite_true, Grid.xsz,
      show ¬ (g * g + rectIdx q < g * g) by omega,
      show g * g + rectIdx q < g * g + nRect g by omega, ite_false, Nat.add_sub_cancel_left]
    exact ExpBridge_cellL dN o q b
  · have hq := rectIdx_lt q
    have hq' := rectIdx_lt q'
    simp only [ExpBridge_f, xszN, Grid.xsz,
      show ¬ (g * g + rectIdx q < g * g) by omega,
      show g * g + rectIdx q < g * g + nRect g by omega,
      show ¬ (g * g + rectIdx q' < g * g) by omega,
      show g * g + rectIdx q' < g * g + nRect g by omega, ite_true, ite_false]
  · have hq := rectIdx_lt q
    have hq' := rectIdx_lt q'
    simp only [ExpBridge_f, xszN, Grid.xsz,
      show ¬ (g * g + rectIdx q < g * g) by omega,
      show g * g + rectIdx q < g * g + nRect g by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g + nRect g) by omega, ite_true, ite_false,
      show g * g + nRect g + rectIdx q' - g * g - nRect g = rectIdx q' by omega,
      Nat.add_sub_cancel_left, (rectIdx_injective g).eq_iff]
  · have hb := (finProdFinEquiv b).isLt
    have hq := rectIdx_lt q
    simp only [ExpBridge_f, xszN, hb, ite_true, Grid.xsz,
      show ¬ (g * g + nRect g + rectIdx q < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q < g * g + nRect g) by omega, ite_false,
      show g * g + nRect g + rectIdx q - g * g - nRect g = rectIdx q by omega]
    exact ExpBridge_cellR dN o q b
  · have hq := rectIdx_lt q
    have hq' := rectIdx_lt q'
    simp only [ExpBridge_f, xszN, Grid.xsz,
      show ¬ (g * g + rectIdx q' < g * g) by omega,
      show g * g + rectIdx q' < g * g + nRect g by omega,
      show ¬ (g * g + nRect g + rectIdx q < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q < g * g + nRect g) by omega, ite_true, ite_false,
      show g * g + nRect g + rectIdx q - g * g - nRect g = rectIdx q by omega,
      Nat.add_sub_cancel_left, (rectIdx_injective g).eq_iff]
  · have hq := rectIdx_lt q
    have hq' := rectIdx_lt q'
    simp only [ExpBridge_f, xszN, Grid.xsz,
      show ¬ (g * g + nRect g + rectIdx q < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q < g * g + nRect g) by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g) by omega,
      show ¬ (g * g + nRect g + rectIdx q' < g * g + nRect g) by omega, ite_false]

private noncomputable def ExpBridge_σ (g : ℕ) : Grid.XV g ≃ Fin (g * g + 2 * nRect g) :=
  Equiv.ofBijective _ (ExpBridge_f_bij g)

theorem CG_exp_Z (g : ℕ) (dN : ℕ → ℕ → ℕ)
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < gridD g dN e) (o : Bool) (r : ℕ → ℕ)
    (Lf Rf : ℕ → ℕ → ℕ → ℕ → ℤ) (envF : ℕ → (ℕ → ℕ) → R) :
    (CG_exp g dN o r Lf Rf envF).Z =
      (Grid.expGI hd o (fun q => r (rectIdx q)) (fun q => Lf (rectIdx q))
        (fun q => Rf (rectIdx q))).Z R
        (fun o' => gmap (toSym2 (g * g) dN) o' R (nfEnvOf (g * g) dN envF)) := by
  let σ : (Grid.expGI hd o (fun q => r (rectIdx q)) (fun q => Lf (rectIdx q))
      (fun q => Rf (rectIdx q))).ι ≃ Fin (CG_exp g dN o r Lf Rf envF).N := ExpBridge_σ g
  have hσ : ∀ v, (σ v : ℕ) = (ExpBridge_f g v : ℕ) := fun _ => rfl
  refine CG_Z_eq_GI_Z _ _ _ σ (Grid.xd (gridD g dN) o (fun q => r (rectIdx q)))
    (fun _ => Equiv.refl _) ?_ ?_
  · intro a b _
    obtain ⟨u, rfl⟩ := σ.surjective a
    obtain ⟨v, rfl⟩ := σ.surjective b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact ExpBridge_xsz dN o r u v
  · intro a z
    have key : ∀ w : ℕ → ℕ, (∀ u (hu : u ≠ σ.symm a), w (σ u) = (z ⟨u, hu⟩).val) →
        (CG_exp g dN o r Lf Rf envF).F a w =
          (Grid.expGI hd o (fun q => r (rectIdx q)) (fun q => Lf (rectIdx q))
            (fun q => Rf (rectIdx q))).F (σ.symm a) z R
            (fun o' => gmap (toSym2 (g * g) dN) o' R (nfEnvOf (g * g) dN envF)) := by
      intro w hw
      generalize hv : σ.symm a = v at z hw ⊢
      obtain rfl : a = σ v := σ.symm_apply_eq.mp hv
      rcases v with c | q | q
      · change (CG_exp g dN o r Lf Rf envF).F (finProdFinEquiv c).val w = _
        have hc := (finProdFinEquiv c).isLt
        dsimp only [CG_exp]
        simp only [hc, ite_true]
        show envF _ _ = envF _ _
        congr 1
        funext b
        dsimp only
        by_cases hb : b < g * g ∧ b ≠ (finProdFinEquiv c).val
        · obtain ⟨d, rfl⟩ : ∃ d, (finProdFinEquiv d).val = b :=
            ⟨finProdFinEquiv.symm ⟨b, hb.1⟩, by simp [Nat.mod_add_div]⟩
          have hdc : d ≠ c := fun e => hb.2 (by rw [e])
          have hne : (⟨(finProdFinEquiv d).val, hb.1⟩ : Fin (g * g)) ≠ finProdFinEquiv c :=
            fun e => hdc (finProdFinEquiv.injective (by rw [← e]))
          rw [ite_eq_left_of_eq_true _ _ (eq_true hb), dite_eq_left_of_eq_true (eq_true hb.1), dite_eq_left_of_eq_true (eq_true hne)]
          simp only [zsymm, Fin.eta, Equiv.symm_apply_apply]
          have hz : ∀ x y (hx : x ≠ Sum.inl c) (hy : y ≠ Sum.inl c), x = y →
              (z ⟨x, hx⟩).val = (z ⟨y, hy⟩).val := by
            intro x y hx hy h; subst h; rfl
          rw [ExpBridge_dc]
          by_cases hal : Grid.AlignedE s(c, d)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ((ExpBridge_aligned c d).2 hal)),
              dite_eq_left_of_eq_true (eq_true hal)]
            have w0 : w (finProdFinEquiv d).val = (z ⟨.inl d, Grid.inl_ne_inl hdc⟩).val :=
              hw (.inl d) (Grid.inl_ne_inl hdc)
            rw [w0]
            congr 1
            exact hz _ _ _ _ (by simp)
          · have h1 := Grid.fst_ne_of_not_aligned hdc hal
            have h2 := Grid.snd_ne_of_not_aligned hdc hal
            rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hal ((ExpBridge_aligned c d).1 h))),
              dite_eq_right_of_eq_false (eq_false hal)]
            rw [ExpBridge_rectOf c d h1 h2]
            have hN := ExpBridge_cornerIdx (Grid.rectOf c d h1 h2) c
            have hiff : (cornerIdxN g (rectIdx (Grid.rectOf c d h1 h2)) (finProdFinEquiv c) = 0 ∨
                cornerIdxN g (rectIdx (Grid.rectOf c d h1 h2)) (finProdFinEquiv c) = lkN o) ↔
                (Grid.cornerIdx (Grid.rectOf c d h1 h2) c = 0 ∨
                  Grid.cornerIdx (Grid.rectOf c d h1 h2) c = Grid.lk o) := by
              rw [hN, ExpBridge_lk]
              exact or_congr (@Fin.val_inj 4 _ 0) Fin.val_inj
            have e1 : Grid.rectOf c (finProdFinEquiv.symm (finProdFinEquiv d))
                (by simpa using h1) (by simpa using h2) = Grid.rectOf c d h1 h2 := by
              simp only [Equiv.symm_apply_apply]
            by_cases hcnd : Grid.cornerIdx (Grid.rectOf c d h1 h2) c = 0 ∨
                Grid.cornerIdx (Grid.rectOf c d h1 h2) c = Grid.lk o
            · simp only [hiff.2 hcnd, hcnd, ite_true]
              have w0 : w (g * g + rectIdx (Grid.rectOf c d h1 h2)) =
                  (z ⟨.inr (.inl (Grid.rectOf c d h1 h2)), Grid.inr_inl_ne_inl⟩).val :=
                hw (.inr (.inl (Grid.rectOf c d h1 h2))) Grid.inr_inl_ne_inl
              rw [w0]
              congr 1
              exact hz _ _ _ _ (by rw [e1])
            · simp only [(not_congr hiff).2 hcnd, hcnd, ite_false]
              have w0 : w (g * g + nRect g + rectIdx (Grid.rectOf c d h1 h2)) =
                  (z ⟨.inr (.inr (Grid.rectOf c d h1 h2)), Grid.inr_inr_ne_inl⟩).val :=
                hw (.inr (.inr (Grid.rectOf c d h1 h2))) Grid.inr_inr_ne_inl
              rw [w0]
              congr 1
              exact hz _ _ _ _ (by rw [e1])
        · simp only [hb, ite_false]
          split_ifs with h1 h2
          · exact absurd ⟨h1, fun e => h2 (Fin.ext e)⟩ hb
          · rfl
          · rfl
      · change (CG_exp g dN o r Lf Rf envF).F (g * g + rectIdx q) w = _
        have hq := rectIdx_lt q
        dsimp only [CG_exp]
        simp only [show ¬ (g * g + rectIdx q < g * g) by omega,
          show g * g + rectIdx q < g * g + nRect g by omega, ite_true, ite_false,
          Nat.add_sub_cancel_left]
        have h0 : cornerN g (rectIdx q) 0 = (finProdFinEquiv (q.corner 0)).val :=
          cornerN_rectIdx q 0
        have h1 : cornerN g (rectIdx q) (lkN o) = (finProdFinEquiv (q.corner (Grid.lk o))).val := by
          rw [← cornerN_rectIdx q (Grid.lk o)]; cases o <;> rfl
        have w0 : w (finProdFinEquiv (q.corner 0)).val = (z ⟨.inl (q.corner 0), Grid.inl_ne_inr_inl⟩).val :=
          hw (.inl (q.corner 0)) Grid.inl_ne_inr_inl
        have w1 : w (finProdFinEquiv (q.corner (Grid.lk o))).val =
            (z ⟨.inl (q.corner (Grid.lk o)), Grid.inl_ne_inr_inl⟩).val :=
          hw (.inl (q.corner (Grid.lk o))) Grid.inl_ne_inr_inl
        have w2 : w (g * g + nRect g + rectIdx q) =
            (z ⟨.inr (.inr q), Grid.inr_inr_ne_inr_inl⟩).val :=
          hw (.inr (.inr q)) Grid.inr_inr_ne_inr_inl
        rw [h0, h1, w0, w1, w2]
        rfl
      · change (CG_exp g dN o r Lf Rf envF).F (g * g + nRect g + rectIdx q) w = _
        have hq := rectIdx_lt q
        dsimp only [CG_exp]
        simp only [show ¬ (g * g + nRect g + rectIdx q < g * g) by omega,
          show ¬ (g * g + nRect g + rectIdx q < g * g + nRect g) by omega, ite_false,
          show g * g + nRect g + rectIdx q - g * g - nRect g = rectIdx q by omega]
        have h0 : cornerN g (rectIdx q) 3 = (finProdFinEquiv (q.corner 3)).val :=
          cornerN_rectIdx q 3
        have h1 : cornerN g (rectIdx q) (rkN o) = (finProdFinEquiv (q.corner (Grid.rk o))).val := by
          rw [← cornerN_rectIdx q (Grid.rk o)]; cases o <;> rfl
        have w0 : w (finProdFinEquiv (q.corner 3)).val = (z ⟨.inl (q.corner 3), Grid.inl_ne_inr_inr⟩).val :=
          hw (.inl (q.corner 3)) Grid.inl_ne_inr_inr
        have w1 : w (finProdFinEquiv (q.corner (Grid.rk o))).val =
            (z ⟨.inl (q.corner (Grid.rk o)), Grid.inl_ne_inr_inr⟩).val :=
          hw (.inl (q.corner (Grid.rk o))) Grid.inl_ne_inr_inr
        have w2 : w (g * g + rectIdx q) =
            (z ⟨.inr (.inl q), Grid.inr_inl_ne_inr_inr⟩).val :=
          hw (.inr (.inl q)) Grid.inr_inl_ne_inr_inr
        rw [h0, h1, w0, w1, w2]
        rfl
    apply key
    intro u hu
    have hne : σ u ≠ a := fun h => hu (σ.symm_apply_eq.mpr h.symm).symm
    have hz : ∀ x y (hx : x ≠ σ.symm a) (hy : y ≠ σ.symm a), x = y →
        (z ⟨x, hx⟩).val = (z ⟨y, hy⟩).val := by
      intro x y hx hy h; subst h; rfl
    rw [dite_eq_left_of_eq_true (eq_true (σ u).isLt)]
    simp only [Fin.eta]
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact hz _ _ _ _ (Equiv.symm_apply_apply σ u)

end RingCSP.Alg
