module

public import RingCSP.Rcsp.GroupSolve
public import RingCSP.Rcsp.GridSplit
public import RingCSP.Rcsp.GridWidths
public import RingCSP.Rcsp.GridInner
public import RingCSP.Rcsp.AmpDecomp
public import RingCSP.Rcsp.GIMerge

@[expose] public section

namespace RingCSP.Rcsp.Grid

open Finset

/-- `4 · #rectangles ≤ g⁴`. -/
private theorem four_card_rect_le (g : ℕ) : 4 * Fintype.card (Rect g) ≤ g ^ 4 := by
  let P1 : Finset (Fin g × Fin g) := univ.filter fun p => p.1 < p.2
  let P2 : Finset (Fin g × Fin g) := univ.filter fun p => p.2 < p.1
  have hsw : P1.card = P2.card := by
    apply Finset.card_nbij' Prod.swap Prod.swap
    · intro p hp; simp_all [P1, P2]
    · intro p hp; simp_all [P1, P2]
    · intro p _; rfl
    · intro p _; rfl
  have hdisj : P1 ∩ P2 = ∅ := by
    ext p
    simp only [P1, P2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    intro h1 h2
    exact lt_asymm h1 h2
  have hunion := Finset.card_union_add_card_inter P1 P2
  rw [hdisj, Finset.card_empty] at hunion
  have hle : (P1 ∪ P2).card ≤ g * g := by
    have := Finset.card_le_univ (P1 ∪ P2)
    simpa [Fintype.card_prod] using this
  have h2 : 2 * P1.card ≤ g * g := by omega
  have hRect : Fintype.card (Rect g) ≤ P1.card * P1.card := by
    rw [← Finset.card_product, ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun q : Rect g => (q.1.1, q.1.2))
    · intro q _
      rw [Finset.mem_coe, Finset.mem_product]
      simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨q.2.1, q.2.2⟩
    · intro a _ b _ h
      exact Subtype.ext h
  calc 4 * Fintype.card (Rect g) ≤ 4 * (P1.card * P1.card) := Nat.mul_le_mul_left 4 hRect
    _ = (2 * P1.card) * (2 * P1.card) := by ring
    _ ≤ (g * g) * (g * g) := Nat.mul_le_mul h2 h2
    _ = g ^ 4 := by ring

/-- `0 ≤ log₂ 12 ≤ 4`. -/
private theorem logb_two_twelve :
    0 ≤ Real.logb 2 12 ∧ Real.logb 2 12 ≤ 4 := by
  refine ⟨Real.logb_nonneg (by norm_num) (by norm_num), ?_⟩
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Splitting a sum over rectangles into those satisfying `p` (weight `≤ λL/2`) and the others
(weight `≤ 2λ`). -/
private theorem sum_split_le {g : ℕ} (p : Rect g → Prop) [DecidablePred p] (f : Rect g → ℝ)
    (lam L : ℝ) (hL4 : L ≤ 4) (hlam : 0 ≤ lam)
    (hf2 : ∀ q, f q ≤ 2 * lam) (hp : ∀ q, p q → f q ≤ lam * L / 2)
    (hcard : (Fintype.card (Rect g) : ℝ) ≤ 2 * ((univ.filter p).card : ℝ)) :
    ∑ q, f q ≤ (Fintype.card (Rect g) : ℝ) * lam * (1 + L / 4) := by
  have hs := Finset.sum_filter_add_sum_filter_not univ p f
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Rect g))) p
  rw [Finset.card_univ] at hc
  have hc' : ((univ.filter p).card : ℝ) + ((univ.filter (fun q => ¬ p q)).card : ℝ)
      = (Fintype.card (Rect g) : ℝ) := by exact_mod_cast hc
  have h1 : ∑ q ∈ univ.filter p, f q ≤ ((univ.filter p).card : ℝ) * (lam * L / 2) := by
    have := Finset.sum_le_card_nsmul (univ.filter p) f (lam * L / 2)
      (fun q hq => hp q (Finset.mem_filter.1 hq).2)
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ q ∈ univ.filter (fun q => ¬ p q), f q
      ≤ ((univ.filter (fun q => ¬ p q)).card : ℝ) * (2 * lam) := by
    have := Finset.sum_le_card_nsmul (univ.filter (fun q => ¬ p q)) f (2 * lam)
      (fun q _ => hf2 q)
    simpa [nsmul_eq_mul] using this
  rw [← hs]
  have hBA : ((univ.filter (fun q => ¬ p q)).card : ℝ) ≤ ((univ.filter p).card : ℝ) := by
    linarith
  have hk : 0 ≤ (((univ.filter p).card : ℝ) - ((univ.filter (fun q => ¬ p q)).card : ℝ)) *
      lam * (1 - L / 4) := by
    apply mul_nonneg (mul_nonneg (by linarith) hlam) (by linarith)
  rw [← hc']
  nlinarith [hk, h1, h2]

/-- The weights `log₂ r q` of the rectangles, with `r q ≤ 4^λ` and `r q ≤ 12^{λ/2}` on `p`. -/
private theorem sum_logb_rect_le {g : ℕ} (lam : ℕ) (r : Rect g → ℕ)
    (p : Rect g → Prop) [DecidablePred p] (hr1 : ∀ q, 1 ≤ r q) (hr4 : ∀ q, r q ≤ 4 ^ lam)
    (hr12 : ∀ q, p q → (r q : ℝ) ≤ 12 ^ ((lam : ℝ) / 2))
    (hcard : Fintype.card (Rect g) ≤ 2 * (univ.filter p).card) :
    ∑ q, Real.logb 2 (r q : ℝ) ≤
      (Fintype.card (Rect g) : ℝ) * lam * (1 + Real.logb 2 12 / 4) := by
  obtain ⟨hL0, hL4⟩ := logb_two_twelve
  have hpos : ∀ q, (0 : ℝ) < (r q : ℝ) := fun q => by
    have := hr1 q; exact_mod_cast (show 0 < r q by omega)
  have hf0 : ∀ q, 0 ≤ Real.logb 2 (r q : ℝ) := fun q =>
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hr1 q)
  have hf2 : ∀ q, Real.logb 2 (r q : ℝ) ≤ 2 * (lam : ℝ) := by
    intro q
    rw [Real.logb_le_iff_le_rpow (by norm_num) (hpos q)]
    have h4 : (2:ℝ) ^ (2 * (lam : ℝ)) = 4 ^ lam := by
      rw [show (2:ℝ) * lam = ((2 * lam : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_mul]
      norm_num
    rw [h4]
    exact_mod_cast hr4 q
  have hp : ∀ q, p q → Real.logb 2 (r q : ℝ) ≤ (lam : ℝ) * Real.logb 2 12 / 2 := by
    intro q hq
    rw [Real.logb_le_iff_le_rpow (by norm_num) (hpos q)]
    have h2 : (2:ℝ) ^ ((lam : ℝ) * Real.logb 2 12 / 2) = 12 ^ ((lam : ℝ) / 2) := by
      calc (2:ℝ) ^ ((lam : ℝ) * Real.logb 2 12 / 2)
          = (2:ℝ) ^ (Real.logb 2 12 * ((lam : ℝ) / 2)) := by congr 1; ring
        _ = ((2:ℝ) ^ Real.logb 2 12) ^ ((lam : ℝ) / 2) :=
          Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) _ _
        _ = 12 ^ ((lam : ℝ) / 2) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    rw [h2]
    exact hr12 q hq
  have hcard' : (Fintype.card (Rect g) : ℝ) ≤ 2 * ((univ.filter p).card : ℝ) := by
    exact_mod_cast hcard
  exact sum_split_le p (fun q => Real.logb 2 (r q : ℝ)) (lam : ℝ) (Real.logb 2 12)
    hL4 (by positivity) hf2 hp hcard'

/-- The filter of pairs `(a, b)` with `(x, y) = (min a b, max a b)` is `{(x, y), (y, x)}`. -/
private theorem filter_minmax {g : ℕ} (x y : Fin g) (hxy : x < y) :
    (univ.filter fun p : Fin g × Fin g => (x, y) = (min p.1 p.2, max p.1 p.2)) =
      {(x, y), (y, x)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab] at h1
      rw [max_eq_right hab] at h2
      exact Or.inl ⟨h1.symm, h2.symm⟩
    · rw [min_eq_right hab] at h1
      rw [max_eq_left hab] at h2
      exact Or.inr ⟨h2.symm, h1.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [min_eq_left hxy.le, max_eq_right hxy.le]
      exact ⟨rfl, rfl⟩
    · rw [min_eq_right hxy.le, max_eq_left hxy.le]
      exact ⟨rfl, rfl⟩

/-- Each rectangle with lines `x < y` is counted exactly twice over ordered pairs of lines. -/
private theorem sum_pairs_minmax {g : ℕ} (x y : Fin g) (hxy : x < y) (f : ℝ) :
    ∑ a : Fin g, ∑ b : Fin g,
      (if (x, y) = (min a b, max a b) then f else 0) = 2 * f := by
  have hne : ((x, y) : Fin g × Fin g) ≠ (y, x) := by
    intro h
    have := congrArg Prod.fst h
    exact absurd this (ne_of_lt hxy)
  have hm := filter_minmax x y hxy
  have key : ∀ a b : Fin g, ((x, y) = (min a b, max a b)) ↔
      ((a, b) ∈ ({(x, y), (y, x)} : Finset (Fin g × Fin g))) := by
    intro a b
    rw [← hm]
    simp
  simp only [key]
  rw [show (∑ a : Fin g, ∑ b : Fin g,
      if (a, b) ∈ ({(x, y), (y, x)} : Finset (Fin g × Fin g)) then f else 0) =
      ∑ p : Fin g × Fin g, if p ∈ ({(x, y), (y, x)} : Finset (Fin g × Fin g)) then f else 0 from
    (Fintype.sum_prod_type' (fun a b : Fin g =>
      if (a, b) ∈ ({(x, y), (y, x)} : Finset (Fin g × Fin g)) then f else 0)).symm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hne]
  ring

/-- Double counting over ordered pairs of lines: each rectangle lies in `linesRects o A B` for
exactly two ordered pairs `(A, B)`. -/
private theorem sum_linesRects_eq {g : ℕ} (o : Bool) (f : Rect g → ℝ) :
    ∑ a : Fin g, ∑ b : Fin g, ∑ q ∈ linesRects o a b, f q = 2 * ∑ q, f q := by
  have hmem : ∀ (s : Finset (Rect g)), ∑ q ∈ s, f q = ∑ q, if q ∈ s then f q else 0 := by
    intro s
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hcount : ∀ q : Rect g, ∑ a : Fin g, ∑ b : Fin g,
      (if q ∈ linesRects o a b then f q else 0) = 2 * f q := by
    intro q
    cases o
    · have hlt : q.1.2.1 < q.1.2.2 := q.2.2
      have key : ∀ a b : Fin g, (q ∈ linesRects false a b) ↔
          ((q.1.2.1, q.1.2.2) = (min a b, max a b)) := by
        intro a b
        simp [linesRects, Rect.j, Rect.j']
      simp only [key]
      exact sum_pairs_minmax q.1.2.1 q.1.2.2 hlt (f q)
    · have hlt : q.1.1.1 < q.1.1.2 := q.2.1
      have key : ∀ a b : Fin g, (q ∈ linesRects true a b) ↔
          ((q.1.1.1, q.1.1.2) = (min a b, max a b)) := by
        intro a b
        simp [linesRects, Rect.i, Rect.i']
      simp only [key]
      exact sum_pairs_minmax q.1.1.1 q.1.1.2 hlt (f q)
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hmem _))]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun q _ => hcount q), ← Finset.mul_sum]

/-- The bound on the sum of `log₂` of the widths of the merged lines. -/
theorem sum_merge_logb_le {g : ℕ} {d : Sym2 (Cell g) → ℕ}
    (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (o : Bool) (r : Rect g → ℕ)
    (Lf Rf : Rect g → ℕ → ℕ → ℕ → ℤ) {lam : ℕ}
    (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (hr1 : ∀ q, 1 ≤ r q)
    (p : Rect g → Prop) [DecidablePred p] (hr4 : ∀ q, r q ≤ 4 ^ lam)
    (hr12 : ∀ q, p q → (r q : ℝ) ≤ 12 ^ ((lam : ℝ) / 2))
    (hcard : Fintype.card (Rect g) ≤ 2 * (univ.filter p).card) :
    ∑ a : Fin g, ∑ b ∈ univ.erase a,
      Real.logb 2 (Fintype.card (((expGI hd o r Lf Rf).merge (rowMap o)).D s(a, b))) ≤
      (rho * (g : ℝ) ^ 4 + (g : ℝ) ^ 3) * lam := by
  have hS := sum_logb_rect_le lam r p hr1 hr4 hr12 hcard
  have hf0 : ∀ q, 0 ≤ Real.logb 2 (r q : ℝ) := fun q =>
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hr1 q)
  have hpair : ∀ a : Fin g, ∑ b ∈ univ.erase a,
      Real.logb 2 (Fintype.card (((expGI hd o r Lf Rf).merge (rowMap o)).D s(a, b))) ≤
      ∑ b : Fin g, ((g : ℝ) * lam + ∑ q ∈ linesRects o a b, Real.logb 2 (r q : ℝ)) := by
    intro a
    have hg0 : (0 : ℝ) ≤ (g : ℝ) * lam := by positivity
    calc _ ≤ ∑ b ∈ univ.erase a,
          ((g : ℝ) * lam + ∑ q ∈ linesRects o a b, Real.logb 2 (r q : ℝ)) := by
          apply Finset.sum_le_sum
          intro b hb
          exact logb_card_lineD_le hd o r Lf Rf hdle hr1 a b (Finset.ne_of_mem_erase hb).symm
      _ ≤ ∑ b : Fin g, ((g : ℝ) * lam + ∑ q ∈ linesRects o a b, Real.logb 2 (r q : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a univ)
          intro b _ _
          have : 0 ≤ ∑ q ∈ linesRects o a b, Real.logb 2 (r q : ℝ) :=
            Finset.sum_nonneg (fun q _ => hf0 q)
          linarith
  have htot : ∑ a : Fin g, ∑ b : Fin g,
      ((g : ℝ) * lam + ∑ q ∈ linesRects o a b, Real.logb 2 (r q : ℝ)) =
      (g : ℝ) ^ 3 * lam + 2 * ∑ q, Real.logb 2 (r q : ℝ) := by
    simp only [Finset.sum_add_distrib]
    rw [sum_linesRects_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h4 : (4 : ℝ) * Fintype.card (Rect g) ≤ (g : ℝ) ^ 4 := by
    exact_mod_cast four_card_rect_le g
  have hL := logb_two_twelve.1
  have hrho : (0 : ℝ) ≤ rho := by unfold rho; linarith
  have hlam0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have key : 2 * ((Fintype.card (Rect g) : ℝ) * lam * (1 + Real.logb 2 12 / 4)) ≤
      rho * (g : ℝ) ^ 4 * lam := by
    have := mul_le_mul_of_nonneg_right h4 (mul_nonneg hrho hlam0)
    unfold rho at this ⊢
    nlinarith [this]
  calc _ ≤ ∑ a : Fin g, ∑ b : Fin g,
          ((g : ℝ) * lam + ∑ q ∈ linesRects o a b, Real.logb 2 (r q : ℝ)) :=
        Finset.sum_le_sum (fun a _ => hpair a)
    _ = (g : ℝ) ^ 3 * lam + 2 * ∑ q, Real.logb 2 (r q : ℝ) := htot
    _ ≤ (g : ℝ) ^ 3 * lam + 2 * ((Fintype.card (Rect g) : ℝ) * lam * (1 + Real.logb 2 12 / 4)) := by
        linarith [hS]
    _ ≤ (g : ℝ) ^ 3 * lam + rho * (g : ℝ) ^ 4 * lam := by linarith [key]
    _ = (rho * (g : ℝ) ^ 4 + (g : ℝ) ^ 3) * lam := by ring

/-- Costs of the merged constraint functions, from the costs of the originals. -/
private theorem merge_FCost_of {O : Type} (G : GI O) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : G.ι → κ) {t T : ℕ} (h : G.FCost t)
    (hT : ∀ A : κ, Fintype.card (G.InnerAsg π A) *
      (Fintype.card {a : G.ι // π a = A} * (t + 1) + 2) + 1 ≤ T) :
    (G.merge π).FCost T :=
  fun A z => (RingCSP.Rcsp.GI.cost_merge_F G π h A z).mono (hT A)

/-- The cost of one map `σ`, for any number `g` of lines. -/
private theorem cost_ZC_gen {g : ℕ} (K : ℕ) (hK : 1 ≤ K) {e κ : ℝ} (hA : Achievable K e κ)
    (lam : ℕ) (hlam : 1 ≤ lam) (d : Sym2 (Cell g) → ℕ)
    (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e)
    (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (σ : Rect g → Bool) :
    OCost (ZC hd (pieceOf lam σ)) (ampTerm K g lam e κ) := by
  have hZ : OVal.Eq (ZC hd (pieceOf lam σ))
      (expGI hd (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ)).Z := by
    intro R _ env
    exact (Z_expGI hd (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ)
      (pieceOf lam σ) (decomp_pieceOf d σ) R env).symm
  have hMZ : OVal.Eq
      ((expGI hd (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ)).merge
        (rowMap (orient σ))).Z
      (expGI hd (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ)).Z :=
    RingCSP.Rcsp.GI.Z_merge _ _
  have hEq : OVal.Eq
      ((expGI hd (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ)).merge
        (rowMap (orient σ))).Z (ZC hd (pieceOf lam σ)) := by
    intro R _ env
    exact (hMZ R env).trans (hZ R env).symm
  have hLb : ∀ q a b ℓ, |Lfun d lam σ q a b ℓ| ≤ 2 ^ lam := fun q a b ℓ =>
    abs_Lfun_le d σ q a b ℓ
  have hRb : ∀ q a b ℓ, |Rfun d lam σ q a b ℓ| ≤ 2 ^ lam := fun q a b ℓ =>
    abs_Rfun_le d σ q a b ℓ
  have hFI : (expGI hd (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ)).FCost
      (3 * lam + 7) := FCost_expGI hd (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ)
    hLb hRb
  have hF : ((expGI hd (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ)).merge
      (rowMap (orient σ))).FCost (tRow g lam) :=
    merge_FCost_of _ (rowMap (orient σ)) hFI (fun A => by
      have h1 := card_lineInner_le hd (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ)
        hdle A
      have h2 := card_lineClass_le (orient σ) A
      unfold tRow
      refine Nat.add_le_add_right ?_ 1
      refine Nat.mul_le_mul h1 ?_
      refine Nat.add_le_add_right ?_ 2
      exact Nat.mul_le_mul h2 (by omega))
  have hcardM : ∀ a b : Fin g, a ≠ b →
      1 ≤ Fintype.card (((expGI hd (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ)).merge
        (rowMap (orient σ))).D s(a, b)) := fun a b hab =>
    one_le_card_lineD hd (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ)
      (fun q => one_le_rnk d hd hlam σ q) a b hab
  have hW := sum_merge_logb_le hd (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ)
    hdle (fun q => one_le_rnk d hd hlam σ q) (fun q => σ q = orient σ)
    (fun q => rnk_le d hdle σ q) (fun q hq => rnk_le_of_eq d σ q hq)
    (card_le_two_mul_orient σ)
  have hP := fun a : Fin g => sum_logb_card_lineD_le hd (orient σ) (rnk d lam σ)
    (Lfun d lam σ) (Rfun d lam σ) hdle (fun q => one_le_rnk d hd hlam σ q)
    (fun q => rnk_le d hdle σ q) a
  have key := cost_Z_grouped _ K hK hA (tRow g lam) hF hcardM
    ((rho * (g : ℝ) ^ 4 + (g : ℝ) ^ 3) * lam) ((g : ℝ) ^ 3 * lam) hW hP
  have hc : Fintype.card (((expGI hd (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ)).merge
      (rowMap (orient σ))).ι) = g := Fintype.card_fin g
  have key2 : OCost (((expGI hd (orient σ) (rnk d lam σ) (Lfun d lam σ) (Rfun d lam σ)).merge
      (rowMap (orient σ))).Z) (ampTerm K g lam e κ) := by
    unfold ampTerm
    rw [hc] at key
    exact key
  exact key2.congr hEq

theorem cost_ZC_sigma (K : ℕ) (hK : 2 ≤ K) {e κ : ℝ} (hA : Achievable K e κ) (lam : ℕ)
    (hlam : 1 ≤ lam) (d : Sym2 (Cell (K ^ 6)) → ℕ)
    (hd : ∀ e : Sym2 (Cell (K ^ 6)), ¬ e.IsDiag → 0 < d e)
    (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (σ : Rect (K ^ 6) → Bool) :
    OCost (ZC hd (pieceOf lam σ)) (ampTerm K (K ^ 6) lam e κ) :=
  cost_ZC_gen K (by omega) hA lam hlam d hd hdle σ

end RingCSP.Rcsp.Grid
