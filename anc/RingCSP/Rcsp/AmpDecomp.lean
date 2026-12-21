module

public import RingCSP.Rcsp.AmpDefs
public import RingCSP.Rcsp.CrossSplit
public import RingCSP.Rcsp.CrossRow
public import RingCSP.Rcsp.CrossCol
public import RingCSP.Rcsp.CrossCount

@[expose] public section

namespace RingCSP.Rcsp.Grid

open Finset
open _root_.RingCSP.Rcsp.Cross

variable {g : ℕ} (d : Sym2 (Cell g) → ℕ) {lam : ℕ}

private theorem corner_ne_03 (q : Rect g) : q.corner 0 ≠ q.corner 3 := by
  intro h
  have h1 : q.1.1.1 = q.1.1.2 := by
    have := congrArg Prod.fst h
    simpa [Rect.corner, Rect.i, Rect.i'] using this
  exact absurd h1 (ne_of_lt q.2.1)

private theorem corner_ne_12 (q : Rect g) : q.corner 1 ≠ q.corner 2 := by
  intro h
  have h1 : q.1.1.1 = q.1.1.2 := by
    have := congrArg Prod.fst h
    simpa [Rect.corner, Rect.i, Rect.i'] using this
  exact absurd h1 (ne_of_lt q.2.1)

private theorem d1_pos (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (q : Rect g) :
    0 < d1 d q :=
  hd _ (fun h => corner_ne_03 q (Sym2.mk_isDiag_iff.mp h))

private theorem d2_pos (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (q : Rect g) :
    0 < d2 d q :=
  hd _ (fun h => corner_ne_12 q (Sym2.mk_isDiag_iff.mp h))

private theorem d1_le (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (q : Rect g) :
    d1 d q ≤ 2 ^ lam :=
  hdle _ (fun h => corner_ne_03 q (Sym2.mk_isDiag_iff.mp h))

private theorem d2_le (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (q : Rect g) :
    d2 d q ≤ 2 ^ lam :=
  hdle _ (fun h => corner_ne_12 q (Sym2.mk_isDiag_iff.mp h))

/-- A sum over the labels `ℓ < L.card` of a function of the `ℓ`-th element of `L.toList`
is the sum over `L`. -/
private theorem sum_range_getD_eq {α β : Type} [Inhabited α] [AddCommMonoid β] (L : Finset α)
    (f : α → β) :
    ∑ ℓ ∈ Finset.range L.card, f (L.toList.getD ℓ default) = ∑ ω ∈ L, f ω := by
  rw [← Finset.length_toList L]
  apply Finset.sum_nbij (fun ℓ => L.toList.getD ℓ default)
  · intro ℓ hℓ
    rw [Finset.mem_range] at hℓ
    rw [List.getD_eq_getElem _ _ hℓ]
    exact Finset.mem_toList.mp (List.getElem_mem _)
  · intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    dsimp only at hab
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hab
    exact (List.Nodup.getElem_inj_iff (Finset.nodup_toList L)).mp hab
  · intro ω hω
    obtain ⟨ℓ, hℓ, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr (Finset.mem_coe.mp hω))
    refine ⟨ℓ, Finset.mem_coe.mpr (Finset.mem_range.mpr hℓ), ?_⟩
    simp only
    rw [List.getD_eq_getElem _ _ hℓ]
    exact hget
  · intro ℓ _
    rfl

/-- The label sum of the trivial decomposition: only the label `a * d2 + b` contributes. -/
theorem sum_label (d1 d2 : ℕ) (F : ℕ → ℕ → ℤ) (a b : ℕ) (ha : a < d1) (hb : b < d2) :
    ∑ ℓ ∈ Finset.range (d1 * d2), (if ℓ = a * d2 + b then (1 : ℤ) else 0) * F (ℓ / d2) (ℓ % d2)
      = F a b := by
  have hd2 : 0 < d2 := by omega
  have hlt : a * d2 + b < d1 * d2 := by
    have h1 : (a + 1) * d2 ≤ d1 * d2 := Nat.mul_le_mul_right _ ha
    have h2 : (a + 1) * d2 = a * d2 + d2 := by ring
    omega
  rw [Finset.sum_eq_single (a * d2 + b)]
  · have e1 : (a * d2 + b) / d2 = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd2, Nat.div_eq_of_lt hb, zero_add]
    have e2 : (a * d2 + b) % d2 = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    simp only [ite_true, one_mul, e1, e2]
  · intro ℓ _ hne
    simp only [hne, ite_false, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hlt) hnot

private theorem sqrt12_pow (lam : ℕ) : (12 : ℝ) ^ ((lam : ℝ) / 2) ≤ (4 : ℝ) ^ lam := by
  have h2 : (12 : ℝ) ^ ((lam : ℝ) / 2) = ((12 : ℝ) ^ ((1 : ℝ) / 2)) ^ lam := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hs : (12 : ℝ) ^ ((1 : ℝ) / 2) ≤ 4 := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 12 by norm_num), Real.sqrt_nonneg 12]
  have hnn : (0 : ℝ) ≤ (12 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  rw [h2]
  exact pow_le_pow_left₀ hnn hs lam

private theorem le_four_pow_of_real (lam n : ℕ) (h : (n : ℝ) ≤ (12 : ℝ) ^ ((lam : ℝ) / 2)) :
    n ≤ 4 ^ lam := by
  have : (n : ℝ) ≤ ((4 ^ lam : ℕ) : ℝ) := by
    push_cast
    exact h.trans (sqrt12_pow lam)
  exact_mod_cast this

theorem Tnat_eq_piece_add (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) :
    ∀ q x y u v, x < d1 d q → y < d2 d q → u < d2 d q → v < d1 d q →
      Tnat q x y u v = Prow lam q x y u v + Pcol lam q x y u v := by
  intro q x y u v hx hy hu hv
  have hx2 : x < 2 ^ lam := lt_of_lt_of_le hx (d1_le d hdle q)
  have hy2 : y < 2 ^ lam := lt_of_lt_of_le hy (d2_le d hdle q)
  have hu2 : u < 2 ^ lam := lt_of_lt_of_le hu (d2_le d hdle q)
  have hv2 : v < 2 ^ lam := lt_of_lt_of_le hv (d1_le d hdle q)
  have key : (bitsOf lam x = bitsOf lam v ∧ bitsOf lam y = bitsOf lam u) ↔ (x = v ∧ y = u) :=
    ⟨fun h => ⟨bitsOf_inj hx2 hv2 h.1, bitsOf_inj hy2 hu2 h.2⟩,
      fun h => ⟨congrArg (bitsOf lam) h.1, congrArg (bitsOf lam) h.2⟩⟩
  have hT := RingCSP.Rcsp.Cross.T_eq_add (lam := lam) (bitsOf lam x) (bitsOf lam y)
    (bitsOf lam u) (bitsOf lam v)
  show Tnat q x y u v = Trow (bitsOf lam x) (bitsOf lam y) (bitsOf lam u) (bitsOf lam v)
    + Tcol (bitsOf lam x) (bitsOf lam y) (bitsOf lam u) (bitsOf lam v)
  rw [← hT]
  unfold Tnat RingCSP.Rcsp.Cross.T
  by_cases h : x = v ∧ y = u
  · rw [if_pos h, if_pos (key.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (key.mp h'))]

theorem decomp_pieceOf (σ : Rect g → Bool) :
    Decomp d (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ) (pieceOf lam σ) := by
  unfold Decomp
  intro q x y u v hx hy hu hv
  cases ho : orient σ <;> cases hs : σ q
  · -- column cut, `σ q = false`: the piece is `T_col`
    have hm : σ q = orient σ := by rw [hs, ho]
    simp only [pieceOf, rnk, Lfun, Rfun, ho, hs, ↓reduceIte]
    exact (RingCSP.Rcsp.Cross.Tcol_eq_sum _ _ _ _).trans
      (sum_range_getD_eq (Lcol lam) (fun ω => tauCol ω (bitsOf lam x) (bitsOf lam u)
        * betaCol ω (bitsOf lam y) (bitsOf lam v))).symm
  · -- column cut, `σ q = true`: the piece is `T_row`, not matching
    simp only [pieceOf, rnk, Lfun, Rfun, ho, hs, ↓reduceIte]
    exact (sum_label (d1 d q) (d2 d q) (fun p r => Prow lam q p y r v) x u hx (by exact hu)).symm
  · -- row cut, `σ q = false`: the piece is `T_col`, not matching
    simp only [pieceOf, rnk, Lfun, Rfun, ho, hs, ↓reduceIte]
    exact (sum_label (d1 d q) (d2 d q) (fun p r => Pcol lam q p r u v) x y hx hy).symm
  · -- row cut, `σ q = true`: the piece is `T_row`
    have hm : σ q = orient σ := by rw [hs, ho]
    simp only [pieceOf, rnk, Lfun, Rfun, ho, hs, ↓reduceIte]
    exact (RingCSP.Rcsp.Cross.Trow_eq_sum _ _ _ _).trans
      (sum_range_getD_eq (Lrow lam) (fun ω => tauRow ω (bitsOf lam x) (bitsOf lam y)
        * betaRow ω (bitsOf lam u) (bitsOf lam v))).symm

theorem one_le_rnk (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (hlam : 1 ≤ lam)
    (σ : Rect g → Bool) (q : Rect g) : 1 ≤ rnk d lam σ q := by
  unfold rnk
  split_ifs <;> first
    | exact one_le_card_Lrow lam
    | exact one_le_card_Lcol hlam
    | exact Nat.mul_pos (d1_pos d hd q) (d2_pos d hd q)

theorem rnk_le (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (σ : Rect g → Bool) (q : Rect g) :
    rnk d lam σ q ≤ 4 ^ lam := by
  unfold rnk
  split_ifs <;> first
    | exact le_four_pow_of_real lam _ ((card_Lrow_le lam))
    | exact le_four_pow_of_real lam _ ((card_Lcol_le lam))
    | exact (Nat.mul_le_mul (d1_le d hdle q) (d2_le d hdle q)).trans
        (by rw [← mul_pow]; norm_num)

theorem rnk_le_of_eq (σ : Rect g → Bool) (q : Rect g) (hq : σ q = orient σ) :
    (rnk d lam σ q : ℝ) ≤ (12 : ℝ) ^ ((lam : ℝ) / 2) := by
  unfold rnk
  rw [if_pos hq]
  split_ifs
  · exact card_Lrow_le lam
  · exact card_Lcol_le lam

theorem abs_Lfun_le (σ : Rect g → Bool) (q : Rect g) (a b ℓ : ℕ) :
    |Lfun d lam σ q a b ℓ| ≤ 2 ^ lam := by
  have h1 : (1 : ℤ) ≤ 2 ^ lam := one_le_pow₀ (by norm_num)
  unfold Lfun
  split_ifs
  · exact (RingCSP.Rcsp.Cross.abs_tauRow_le _ _ _).trans h1
  · exact (RingCSP.Rcsp.Cross.abs_tauCol_le _ _ _).trans h1
  · rw [abs_one]; exact h1
  · rw [abs_zero]; positivity

theorem abs_Rfun_le (σ : Rect g → Bool) (q : Rect g) (a b ℓ : ℕ) :
    |Rfun d lam σ q a b ℓ| ≤ 2 ^ lam := by
  unfold Rfun
  split_ifs
  · exact RingCSP.Rcsp.Cross.abs_betaRow_le _ _ _
  · exact RingCSP.Rcsp.Cross.abs_betaCol_le _ _ _
  · exact RingCSP.Rcsp.Cross.abs_Tcol_le _ _ _ _
  · exact RingCSP.Rcsp.Cross.abs_Trow_le _ _ _ _

theorem card_le_two_mul_orient (σ : Rect g → Bool) :
    Fintype.card (Rect g) ≤ 2 * (univ.filter fun q => σ q = orient σ).card := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Rect g)))
    (fun q => σ q = true)
  rw [Finset.card_univ] at hsum
  unfold orient
  by_cases h : Fintype.card (Rect g) ≤ 2 * (univ.filter fun q => σ q = true).card
  · simp only [decide_eq_true h]
    exact h
  · simp only [decide_eq_false h]
    simp only [Bool.not_eq_true] at hsum
    omega

end RingCSP.Rcsp.Grid
