module

public import RingCSP.Rcsp.GridDefs
public import RingCSP.Rcsp.GIMergeCost

@[expose] public section

namespace RingCSP.Rcsp.Grid

open Finset

variable {g : ℕ} {d : Sym2 (Cell g) → ℕ} (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e)
  (o : Bool) (r : Rect g → ℕ) (Lf Rf : Rect g → ℕ → ℕ → ℕ → ℤ) {lam : ℕ}

private theorem corner03_ne (q : Rect g) : q.corner 0 ≠ q.corner 3 := by
  intro h
  have h1 := congrArg Prod.fst h
  simp [Rect.corner, Rect.i, Rect.i'] at h1
  exact ne_of_lt q.2.1 h1

private theorem corner12_ne (q : Rect g) : q.corner 1 ≠ q.corner 2 := by
  intro h
  have h1 := congrArg Prod.fst h
  simp [Rect.corner, Rect.i, Rect.i'] at h1
  exact ne_of_lt q.2.1 h1

private theorem xsz_pos (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (o : Bool)
    (r : Rect g → ℕ) (hr : ∀ q, 1 ≤ r q) (a b : XV g) (hab : a ≠ b) :
    0 < xsz d o r a b := by
  have hd1 : ∀ q : Rect g, 0 < d1 d q := fun q => hd _ (mk_not_isDiag (corner03_ne q).symm)
  have hd2 : ∀ q : Rect g, 0 < d2 d q := fun q => hd _ (mk_not_isDiag (corner12_ne q).symm)
  rcases a with a | q | q <;> rcases b with b | q' | q' <;> simp only [xsz, cellL, cellR]
  all_goals first
    | exact Nat.one_pos
    | (split_ifs <;> first
        | exact hd1 _
        | exact hd2 _
        | exact hr _
        | exact Nat.one_pos
        | (apply hd; exact mk_not_isDiag (fun h => hab (by rw [h]))))

private theorem xd_pos (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (o : Bool)
    (r : Rect g → ℕ) (hr : ∀ q, 1 ≤ r q) (e : Sym2 (XV g)) (he : ¬ e.IsDiag) :
    0 < xd d o r e := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => he (by subst h; exact Sym2.mk_isDiag_iff.2 rfl)
    exact xsz_pos hd o r hr a b hab

theorem one_le_card_lineD (hr : ∀ q, 1 ≤ r q) (A B : Fin g) (hAB : A ≠ B) :
    1 ≤ Fintype.card (((expGI hd o r Lf Rf).merge (rowMap o)).D s(A, B)) := by
  refine le_of_le_of_eq ?_ (GI.card_merge_D _ _ _).symm
  apply Nat.one_le_iff_ne_zero.mpr
  rw [Finset.prod_ne_zero_iff]
  intro e _
  have h := xd_pos hd o r hr _ e.1.2
  exact Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨⟨0, h⟩⟩)

private theorem pair_ne {X Y A B : Fin g} (hAB : A ≠ B) (h : s(X, Y) = s(A, B)) : X ≠ Y := by
  intro hXY
  subst hXY
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hAB (h1.symm.trans h2)
  · exact hAB (h2.symm.trans h1)

private theorem logb_two_le_pow (x k : ℕ) (hx : 1 ≤ x) (h : x ≤ 2 ^ k) :
    Real.logb 2 (x : ℝ) ≤ k := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have h' : (x : ℝ) ≤ 2 ^ k := by exact_mod_cast h
  calc Real.logb 2 (x : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ k) :=
        (Real.logb_le_logb (by norm_num) hx' (by positivity)).2 h'
    _ = k := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring

private theorem two_mul_card_filter_le :
    2 * (univ.filter (fun p : Fin g × Fin g => p.1 < p.2)).card ≤ g * g := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin g × Fin g))) (fun p : Fin g × Fin g => p.1 < p.2)
  have h2 : (univ.filter (fun p : Fin g × Fin g => p.1 < p.2)).card ≤
      (univ.filter (fun p : Fin g × Fin g => ¬ p.1 < p.2)).card := by
    refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, not_lt.2 hp.2.le⟩
    · intro p _ p' _ h
      exact Prod.swap_injective h
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
  omega

/-- The cell of line `L` at position `c`: row `L` and column `c` if `o`, else column `L` and row `c`. -/
private def cellAt (o : Bool) (L c : Fin g) : Cell g := if o then (L, c) else (c, L)

/-- The position of a cell along its line. -/
private def posOf (o : Bool) (a : Cell g) : Fin g := if o then a.2 else a.1

/-- The aligned edge between the two lines `A`, `B` at position `c`. -/
private def cEdge (o : Bool) (A B c : Fin g) : Sym2 (XV g) :=
  s(Sum.inl (cellAt o A c), Sum.inl (cellAt o B c))

/-- The rectangle edge between the left and right constraints of `q`. -/
private def rEdge (q : Rect g) : Sym2 (XV g) := s(Sum.inr (Sum.inl q), Sum.inr (Sum.inr q))

private theorem cell_eq_cellAt (o : Bool) (a : Cell g) :
    a = cellAt o (lineOf o a) (posOf o a) := by
  cases o <;> simp [cellAt, lineOf, posOf]

private theorem posOf_eq_of (o : Bool) (a b : Cell g) (hl : lineOf o a ≠ lineOf o b)
    (hal : AlignedE s(a, b)) : posOf o a = posOf o b := by
  unfold AlignedE at hal
  obtain ⟨-, hf | hs⟩ := hal <;> cases o <;>
    simp_all [lineOf, posOf, Sym2.map_mk, Sym2.mk_isDiag_iff]

private theorem aligned_cEdge (o : Bool) (A B : Fin g) (hAB : A ≠ B) (a b : Cell g)
    (hab : s(lineOf o a, lineOf o b) = s(A, B)) (hal : AlignedE s(a, b)) :
    s(Sum.inl a, Sum.inl b) = cEdge o A B (posOf o a) := by
  have hl : lineOf o a ≠ lineOf o b := pair_ne hAB hab
  have hp := posOf_eq_of o a b hl hal
  unfold cEdge
  rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha : a = cellAt o A (posOf o a) := (cell_eq_cellAt o a).trans (by rw [h1])
    have hb : b = cellAt o B (posOf o a) := (cell_eq_cellAt o b).trans (by rw [h2, hp])
    rw [← ha, ← hb]
  · have ha : a = cellAt o B (posOf o a) := (cell_eq_cellAt o a).trans (by rw [h1])
    have hb : b = cellAt o A (posOf o a) := (cell_eq_cellAt o b).trans (by rw [h2, hp])
    rw [← ha, ← hb, Sym2.eq_swap]

private theorem line_corner0 (o : Bool) (q : Rect g) :
    lineOf o (q.corner 0) = rowMap o (Sum.inr (Sum.inl q)) := by
  cases o <;> simp [Rect.corner, lineOf, rowMap, Rect.i, Rect.j]

private theorem line_corner_lk (o : Bool) (q : Rect g) :
    lineOf o (q.corner (lk o)) = rowMap o (Sum.inr (Sum.inl q)) := by
  cases o <;> simp [Rect.corner, lk, lineOf, rowMap, Rect.i, Rect.j]

private theorem line_corner3 (o : Bool) (q : Rect g) :
    lineOf o (q.corner 3) = rowMap o (Sum.inr (Sum.inr q)) := by
  cases o <;> simp [Rect.corner, lineOf, rowMap, Rect.i', Rect.j']

private theorem line_corner_rk (o : Bool) (q : Rect g) :
    lineOf o (q.corner (rk o)) = rowMap o (Sum.inr (Sum.inr q)) := by
  cases o <;> simp [Rect.corner, rk, lineOf, rowMap, Rect.i', Rect.j']

private theorem cellL_one (o : Bool) (q : Rect g) (a : Cell g)
    (h : lineOf o a ≠ rowMap o (Sum.inr (Sum.inl q))) : cellL d o q a = 1 := by
  unfold cellL
  split_ifs with h1 h2
  · exact absurd (by rw [h1]; exact line_corner0 o q) h
  · exact absurd (by rw [h2]; exact line_corner_lk o q) h
  · rfl

private theorem cellR_one (o : Bool) (q : Rect g) (a : Cell g)
    (h : lineOf o a ≠ rowMap o (Sum.inr (Sum.inr q))) : cellR d o q a = 1 := by
  unfold cellR
  split_ifs with h1 h2
  · exact absurd (by rw [h1]; exact line_corner3 o q) h
  · exact absurd (by rw [h2]; exact line_corner_rk o q) h
  · rfl

private theorem minmax_of_lt {p1 p2 A B : Fin g} (hlt : p1 < p2) (h : s(p1, p2) = s(A, B)) :
    (p1, p2) = (min A B, max A B) := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2; rw [min_eq_left hlt.le, max_eq_right hlt.le]
  · subst h1; subst h2; rw [min_eq_right hlt.le, max_eq_left hlt.le]

private theorem mem_linesRects_of (o : Bool) (q : Rect g) (A B : Fin g)
    (h : s(rowMap o (Sum.inr (Sum.inl q)), rowMap o (Sum.inr (Sum.inr q))) = s(A, B)) :
    q ∈ linesRects o A B := by
  unfold linesRects
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  cases o
  · exact minmax_of_lt q.2.2 h
  · exact minmax_of_lt q.2.1 h

private theorem card_filter_le_of_inj {α β : Type} [Fintype α] (p : α → Prop)
    (dp : DecidablePred p) (f : α → β) (hinj : ∀ a b : α, p a → p b → f a = f b → a = b)
    (t : Finset β) (hmap : ∀ a, p a → f a ∈ t) : (univ.filter p).card ≤ t.card := by
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    exact hmap a ha.2
  · intro a ha b hb h
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact hinj a b ha.2 hb.2 h

private theorem sum_ite_const_le {α : Type} [Fintype α] (p : α → Prop) (dp : DecidablePred p)
    (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : (univ.filter p).card ≤ n) :
    ∑ x : α, (if p x then c else 0) ≤ (n : ℝ) * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hc

private theorem sum_ite_eq_le {α : Type} [Fintype α] (p : α → Prop) (dp : DecidablePred p)
    (hsub : ∀ a b : α, p a → p b → a = b) (c : ℝ) (hc : 0 ≤ c) :
    ∑ x : α, (if p x then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (univ.filter p).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb =>
      hsub a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
  calc ((univ.filter p).card : ℝ) * c ≤ 1 * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hc
    _ = c := one_mul c

theorem card_linesRects_le_filter (A B : Fin g) :
    (linesRects o A B).card ≤ (univ.filter (fun p : Fin g × Fin g => p.1 < p.2)).card := by
  have hinj : Set.InjOn
      (fun q : Rect g => if o then (q.1.2.1, q.1.2.2) else (q.1.1.1, q.1.1.2))
      ↑(linesRects o A B) := by
    rintro ⟨⟨⟨i, i'⟩, ⟨j, j'⟩⟩, hp⟩ hq ⟨⟨⟨k, k'⟩, ⟨l, l'⟩⟩, hp'⟩ hq' h
    simp only [linesRects, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq, Rect.i, Rect.i', Rect.j, Rect.j'] at hq hq' h
    apply Subtype.ext
    cases o <;> simp_all [Prod.ext_iff]
  refine Finset.card_le_card_of_injOn
    (fun q : Rect g => if o then (q.1.2.1, q.1.2.2) else (q.1.1.1, q.1.1.2)) ?_ hinj
  intro q _
  rw [Finset.mem_coe, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  cases o
  · exact q.2.1
  · exact q.2.2

open Classical in
private theorem pt_bound (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e)
    (hdle : ∀ E : Sym2 (Cell g), ¬ E.IsDiag → d E ≤ 2 ^ lam) (hr : ∀ q, 1 ≤ r q)
    (A B : Fin g) (hAB : A ≠ B) (x : Sym2 (XV g)) (hx : x.map (rowMap o) = s(A, B)) :
    Real.logb 2 (xd d o r x) ≤
      (if x ∈ univ.image (cEdge o A B) then (lam : ℝ) else 0) +
        ∑ q ∈ linesRects o A B, (if x = rEdge q then Real.logb 2 (r q) else 0) := by
  have htm : ∀ (y : Sym2 (XV g)) (q : Rect g),
      0 ≤ (if y = rEdge q then Real.logb 2 (r q) else 0) := by
    intro y q
    split_ifs
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hr q)
    · exact le_rfl
  have hI : ∀ y : Sym2 (XV g), 0 ≤ (if y ∈ univ.image (cEdge o A B) then (lam : ℝ) else 0) := by
    intro y
    split_ifs
    · positivity
    · exact le_rfl
  have hS : ∀ y : Sym2 (XV g),
      0 ≤ ∑ q ∈ linesRects o A B, (if y = rEdge q then Real.logb 2 (r q) else 0) :=
    fun y => Finset.sum_nonneg fun q _ => htm y q
  have hfin : ∀ n : ℕ, n = 1 → ∀ c : ℝ, 0 ≤ c → Real.logb 2 (n : ℝ) ≤ c := by
    intro n hn c hc
    subst hn
    simpa using hc
  have hrect : ∀ q q' : Rect g,
      s(rowMap o (Sum.inr (Sum.inl q)), rowMap o (Sum.inr (Sum.inr q'))) = s(A, B) →
      Real.logb 2 (xsz d o r (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr q'))) ≤
        (if s(Sum.inr (Sum.inl q), Sum.inr (Sum.inr q')) ∈ univ.image (cEdge o A B) then
            (lam : ℝ) else 0) +
          ∑ p ∈ linesRects o A B,
            (if s(Sum.inr (Sum.inl q), Sum.inr (Sum.inr q')) = rEdge p then
              Real.logb 2 (r p) else 0) := by
    intro q q' hq
    by_cases hqq : q = q'
    · subst hqq
      have hmem := mem_linesRects_of o q A B hq
      have hterm : (if s(Sum.inr (Sum.inl q), Sum.inr (Sum.inr q)) = rEdge q then
          Real.logb 2 (r q) else 0) = Real.logb 2 (r q) := if_pos rfl
      have hsingle : (if s(Sum.inr (Sum.inl q), Sum.inr (Sum.inr q)) = rEdge q then
            Real.logb 2 (r q) else 0) ≤ ∑ p ∈ linesRects o A B,
              (if s(Sum.inr (Sum.inl q), Sum.inr (Sum.inr q)) = rEdge p then
                Real.logb 2 (r p) else 0) :=
        Finset.single_le_sum (f := fun p => if s(Sum.inr (Sum.inl q), Sum.inr (Sum.inr q)) = rEdge p then
          Real.logb 2 (r p) else 0) (fun p _ => htm _ p) hmem
      have hx1 : xsz d o r (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr q)) = r q := by
        simp [xsz]
      rw [hx1]
      have := hI s(Sum.inr (Sum.inl q), Sum.inr (Sum.inr q))
      linarith
    · have hx1 : xsz d o r (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr q')) = 1 := by
        simp [xsz, hqq]
      rw [hx1, Nat.cast_one, Real.logb_one]
      exact add_nonneg (hI _) (hS _)
  induction x using Sym2.ind with
  | _ u v =>
  rw [Sym2.map_mk] at hx
  show Real.logb 2 ((xsz d o r u v : ℕ) : ℝ) ≤ _
  rcases u with a | q | q <;> rcases v with b | q' | q'
  · by_cases hal : AlignedE s(a, b)
    · have hnd : ¬ s(a, b).IsDiag := by
        unfold AlignedE at hal
        exact hal.1
      have hIm : s(Sum.inl a, Sum.inl b) ∈ univ.image (cEdge o A B) := by
        rw [Finset.mem_image]
        exact ⟨posOf o a, Finset.mem_univ _, (aligned_cEdge o A B hAB a b hx hal).symm⟩
      have hxsz : xsz d o r (Sum.inl a) (Sum.inl b) = d s(a, b) := by simp [xsz, hal]
      have hle := logb_two_le_pow (d s(a, b)) lam (hd _ hnd) (hdle _ hnd)
      rw [hxsz, if_pos hIm]
      have := hS s(Sum.inl a, Sum.inl b)
      linarith
    · refine hfin _ ?_ _ (add_nonneg (hI _) (hS _))
      simp [xsz, hal]
  · refine hfin _ ?_ _ (add_nonneg (hI _) (hS _))
    simp only [xsz]
    exact cellL_one o q' a (pair_ne hAB hx)
  · refine hfin _ ?_ _ (add_nonneg (hI _) (hS _))
    simp only [xsz]
    exact cellR_one o q' a (pair_ne hAB hx)
  · refine hfin _ ?_ _ (add_nonneg (hI _) (hS _))
    rw [xsz_comm]
    simp only [xsz]
    exact cellL_one o q b (pair_ne hAB (Sym2.eq_swap.trans hx))
  · refine hfin _ ?_ _ (add_nonneg (hI _) (hS _))
    simp [xsz]
  · exact hrect q q' hx
  · refine hfin _ ?_ _ (add_nonneg (hI _) (hS _))
    rw [xsz_comm]
    simp only [xsz]
    exact cellR_one o q b (pair_ne hAB (Sym2.eq_swap.trans hx))
  · have h' := hrect q' q (Sym2.eq_swap.trans hx)
    rw [xsz_comm, Sym2.eq_swap]
    exact h'
  · refine hfin _ ?_ _ (add_nonneg (hI _) (hS _))
    simp [xsz]

open Classical in
theorem logb_card_lineD_le (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (hr : ∀ q, 1 ≤ r q)
    (A B : Fin g) (hAB : A ≠ B) :
    Real.logb 2 (Fintype.card (((expGI hd o r Lf Rf).merge (rowMap o)).D s(A, B))) ≤
      (g : ℝ) * lam + ∑ q ∈ linesRects o A B, Real.logb 2 (r q) := by
  have hcard : Fintype.card (((expGI hd o r Lf Rf).merge (rowMap o)).D s(A, B)) =
      ∏ e : (expGI hd o r Lf Rf).edgesOver (rowMap o) s(A, B), xd d o r e.1.1 :=
    (GI.card_merge_D _ _ _).trans (Finset.prod_congr rfl fun e _ => Fintype.card_fin _)
  have hpos : ∀ e : (expGI hd o r Lf Rf).edgesOver (rowMap o) s(A, B),
      (xd d o r e.1.1 : ℝ) ≠ 0 := fun e => by
    have := xd_pos hd o r hr _ e.1.2
    exact_mod_cast this.ne'
  rw [hcard, Nat.cast_prod, Real.logb_prod _ _ (fun e _ => hpos e)]
  refine (Finset.sum_le_sum fun e _ => pt_bound o r hd hdle hr A B hAB e.1.1 e.2).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine @sum_ite_const_le _ _ _ _ _ (Nat.cast_nonneg _) g ?_
    refine le_trans (@card_filter_le_of_inj _ _ _ _ _ (fun e => e.1.1)
      (fun a b _ _ h => Subtype.ext (Subtype.ext h)) (univ.image (cEdge o A B))
      (fun a ha => ha)) ?_
    exact Finset.card_image_le.trans (by simp)
  · refine (Finset.sum_comm).trans_le (Finset.sum_le_sum fun q _ => ?_)
    have hnn : 0 ≤ Real.logb 2 (r q) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hr q)
    exact @sum_ite_eq_le _ _ _ _ (fun a b ha hb => Subtype.ext (Subtype.ext (ha.trans hb.symm)))
      _ hnn

theorem sum_logb_card_lineD_le (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (hr1 : ∀ q, 1 ≤ r q)
    (hr : ∀ q, r q ≤ 4 ^ lam) (A : Fin g) :
    ∑ B ∈ univ.erase A,
        Real.logb 2 (Fintype.card (((expGI hd o r Lf Rf).merge (rowMap o)).D s(A, B))) ≤
      (g : ℝ) ^ 3 * lam := by
  have hg : 1 ≤ g := Fin.pos A
  have h4 : (4 : ℕ) ^ lam = 2 ^ (2 * lam) := by rw [pow_mul]; norm_num
  have hq : ∀ q, Real.logb 2 (r q) ≤ 2 * (lam : ℝ) := by
    intro q
    have := logb_two_le_pow (r q) (2 * lam) (hr1 q) ((hr q).trans h4.le)
    push_cast at this
    exact this
  have hstep : ∀ B ∈ univ.erase A,
      Real.logb 2 (Fintype.card (((expGI hd o r Lf Rf).merge (rowMap o)).D s(A, B))) ≤
        (g : ℝ) * lam + ((linesRects o A B).card : ℝ) * (2 * lam) := by
    intro B hB
    have hAB : A ≠ B := (Finset.ne_of_mem_erase hB).symm
    refine (logb_card_lineD_le hd o r Lf Rf hdle hr1 A B hAB).trans ?_
    have : ∑ q ∈ linesRects o A B, Real.logb 2 (r q) ≤
        ∑ q ∈ linesRects o A B, (2 * (lam : ℝ)) := Finset.sum_le_sum fun q _ => hq q
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
  have hm : ((univ.erase A).card : ℝ) = (g : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ A), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hg]
    simp
  have hsumN : ∑ B ∈ univ.erase A, ((linesRects o A B).card : ℝ) ≤
      ((univ.erase A).card : ℝ) * ((univ.filter (fun p : Fin g × Fin g => p.1 < p.2)).card : ℝ) := by
    have : ∑ B ∈ univ.erase A, (linesRects o A B).card ≤
        (univ.erase A).card * (univ.filter (fun p : Fin g × Fin g => p.1 < p.2)).card := by
      apply Finset.sum_le_card_nsmul
      intro B _
      exact card_linesRects_le_filter o A B
    exact_mod_cast this
  have hP : (2 : ℝ) * ((univ.filter (fun p : Fin g × Fin g => p.1 < p.2)).card : ℝ) ≤
      (g : ℝ) * g := by exact_mod_cast two_mul_card_filter_le (g := g)
  rw [hm] at hsumN ⊢
  have hG : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hL : (0 : ℝ) ≤ lam := Nat.cast_nonneg lam
  have hML : (0 : ℝ) ≤ ((g : ℝ) - 1) * lam := by
    apply mul_nonneg _ hL
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS2 := mul_le_mul_of_nonneg_right hsumN (by positivity : (0 : ℝ) ≤ 2 * lam)
  have hPG := mul_le_mul_of_nonneg_left hP hML
  have hGL : (0 : ℝ) ≤ (g : ℝ) * lam := mul_nonneg hG hL
  nlinarith [hS2, hPG, hGL]

theorem card_linesRects_le (A B : Fin g) : (linesRects o A B).card ≤ g * g := by
  have h2 := two_mul_card_filter_le (g := g)
  have h3 := card_linesRects_le_filter o A B
  omega

end RingCSP.Rcsp.Grid
