module

public import RingCSP.Rcsp.GridDefs

@[expose] public section

namespace RingCSP.Rcsp.Grid

private theorem cornerIdx_corner {g : ℕ} (q : Rect g) (k : Fin 4) :
    cornerIdx q (q.corner k) = k := by
  obtain ⟨⟨⟨i, i'⟩, ⟨j, j'⟩⟩, hi, hj⟩ := q
  have h1 : i' ≠ i := ne_of_gt hi
  have h2 : j' ≠ j := ne_of_gt hj
  fin_cases k <;> simp [cornerIdx, Rect.corner, Rect.i, Rect.i', Rect.j, Rect.j', h1, h2]

private theorem rectOf_geom {g : ℕ} (a b : Cell g) (h1 : a.1 ≠ b.1) (h2 : a.2 ≠ b.2) :
    a = (rectOf a b h1 h2).corner (cornerIdx (rectOf a b h1 h2) a) ∧
    b = (rectOf a b h1 h2).corner (cornerIdx (rectOf a b h1 h2) a).rev := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only at h1 h2
  rcases lt_or_gt_of_ne h1 with c1 | c1 <;> rcases lt_or_gt_of_ne h2 with c2 | c2 <;>
    simp [rectOf, cornerIdx, Rect.corner, Rect.i, Rect.i', Rect.j, Rect.j', c1.le, c2.le,
      h1, h2]

private theorem corner_ne {g : ℕ} (q : Rect g) (k : Fin 4) :
    (q.corner k).1 ≠ (q.corner k.rev).1 ∧ (q.corner k).2 ≠ (q.corner k.rev).2 := by
  obtain ⟨⟨⟨i, i'⟩, ⟨j, j'⟩⟩, hi, hj⟩ := q
  have h1 : i' ≠ i := ne_of_gt hi
  have h2 : j' ≠ j := ne_of_gt hj
  fin_cases k <;> simp [Rect.corner, Rect.i, Rect.i', Rect.j, Rect.j', h1, h2, h1.symm, h2.symm]

private theorem not_aligned_of {g : ℕ} {a b : Cell g} (h1 : a.1 ≠ b.1) (h2 : a.2 ≠ b.2) :
    ¬ AlignedE s(a, b) := by
  simp [AlignedE, Sym2.map_mk, h1, h2]

private theorem ne_of_fst_ne {g : ℕ} {a b : Cell g} (h1 : a.1 ≠ b.1) : b ≠ a :=
  fun h => h1 (by rw [h])

private theorem val_congr {g : ℕ} {d : Sym2 (Cell g) → ℕ} {P : Sym2 (Cell g) → Prop}
    (x : (e : {e // P e}) → Fin (d e.1)) {e1 e2 : Sym2 (Cell g)} (he : e1 = e2) (h1 : P e1)
    (h2 : P e2) : (x ⟨e1, h1⟩).val = (x ⟨e2, h2⟩).val := by
  subst he; rfl

/-- The copies read off an assignment. -/
private def copiesOf {g : ℕ} {d : Sym2 (Cell g) → ℕ} (x : (gridGI d).Asg) : CopyAsg d := fun q =>
  (x ⟨s(q.corner 0, q.corner 3), mk_not_isDiag (ne_of_fst_ne (corner_ne q 0).1)⟩,
   x ⟨s(q.corner 1, q.corner 2), mk_not_isDiag (ne_of_fst_ne (corner_ne q 1).1)⟩,
   x ⟨s(q.corner 1, q.corner 2), mk_not_isDiag (ne_of_fst_ne (corner_ne q 1).1)⟩,
   x ⟨s(q.corner 0, q.corner 3), mk_not_isDiag (ne_of_fst_ne (corner_ne q 0).1)⟩)

private theorem copyVal_copiesOf {g : ℕ} {d : Sym2 (Cell g) → ℕ} (x : (gridGI d).Asg)
    (q : Rect g) (k : Fin 4) :
    copyVal d (copiesOf x q) k =
      (x ⟨s(q.corner k, q.corner k.rev), mk_not_isDiag (ne_of_fst_ne (corner_ne q k).1)⟩).val := by
  fin_cases k
  · rfl
  · rfl
  · exact val_congr x Sym2.eq_swap _ _
  · exact val_congr x Sym2.eq_swap _ _

/-- The restriction of an assignment to the aligned edges. -/
private def restrictAl {g : ℕ} {d : Sym2 (Cell g) → ℕ} (x : (gridGI d).Asg) : AlAsg d :=
  fun e => x ⟨e.1, e.2.1⟩

private theorem view_copiesOf {g : ℕ} {d : Sym2 (Cell g) → ℕ}
    (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (x : (gridGI d).Asg) (a : Cell g) :
    view hd (restrictAl x) (copiesOf x) a = (gridGI d).nbr x a := by
  funext b
  unfold view
  split_ifs with h
  · rfl
  · apply Fin.ext
    simp only [GI.nbr]
    obtain ⟨g1, g2⟩ := rectOf_geom a b.1 (fst_ne_of_not_aligned b.2 h)
      (snd_ne_of_not_aligned b.2 h)
    rw [copyVal_copiesOf]
    have key : ∀ (e1 e2 : Sym2 (Cell g)) (h1 : ¬ e1.IsDiag) (h2 : ¬ e2.IsDiag), e1 = e2 →
        (x ⟨e1, h1⟩).val % d e2 = (x ⟨e2, h2⟩).val := by
      rintro e1 e2 h1 h2 rfl
      exact Nat.mod_eq_of_lt (x _).2
    exact key _ _ _ _ (by rw [← g1, ← g2]; rfl)

private theorem rectOf_corner {g : ℕ} (q : Rect g) (k : Fin 4) (h1 h2) :
    rectOf (q.corner k) (q.corner k.rev) h1 h2 = q := by
  obtain ⟨⟨⟨i, i'⟩, ⟨j, j'⟩⟩, hi, hj⟩ := q
  apply Subtype.ext
  fin_cases k <;> simp [rectOf, Rect.corner, Rect.i, Rect.i', Rect.j, Rect.j', hi.le, hj.le]

private theorem rectOf_comm {g : ℕ} (a b : Cell g) (h1 h2 h1' h2') :
    rectOf b a h1' h2' = rectOf a b h1 h2 := by
  apply Subtype.ext
  simp [rectOf, min_comm, max_comm]

/-- The value of the diagonal edge `{a, b}` given by the copies at `a`. -/
private def lval {g : ℕ} {d : Sym2 (Cell g) → ℕ} (c : CopyAsg d) (a b : Cell g) : ℕ :=
  if h : a.1 ≠ b.1 ∧ a.2 ≠ b.2 then
    copyVal d (c (rectOf a b h.1 h.2)) (cornerIdx (rectOf a b h.1 h.2) a)
  else 0

private theorem lval_symm {g : ℕ} {d : Sym2 (Cell g) → ℕ} (c : CopyAsg d)
    (hc : ∀ q k, copyVal d (c q) k = copyVal d (c q) k.rev) (a b : Cell g) :
    lval c a b = lval c b a := by
  unfold lval
  by_cases h : a.1 ≠ b.1 ∧ a.2 ≠ b.2
  · have h' : b.1 ≠ a.1 ∧ b.2 ≠ a.2 := ⟨h.1.symm, h.2.symm⟩
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h'), rectOf_comm a b h.1 h.2 h'.1 h'.2]
    obtain ⟨_, g2⟩ := rectOf_geom a b h.1 h.2
    have : cornerIdx (rectOf a b h.1 h.2) b = (cornerIdx (rectOf a b h.1 h.2) a).rev := by
      exact (congrArg (cornerIdx (rectOf a b h.1 h.2)) g2).trans (cornerIdx_corner _ _)
    rw [this, hc]
  · have h' : ¬ (b.1 ≠ a.1 ∧ b.2 ≠ a.2) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

/-- The assignment built from aligned values and consistent copies. -/
private def build {g : ℕ} {d : Sym2 (Cell g) → ℕ}
    (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (y : AlAsg d) (c : CopyAsg d)
    (hc : ∀ q k, copyVal d (c q) k = copyVal d (c q) k.rev) :
    (e : {e : Sym2 (Cell g) // ¬ e.IsDiag}) → Fin (d e.1) := fun e =>
  if h : AlignedE e.1 then y ⟨e.1, h⟩
  else ⟨Sym2.lift ⟨lval c, lval_symm c hc⟩ e.1 % d e.1, Nat.mod_lt _ (hd _ e.2)⟩

private theorem build_corner {g : ℕ} {d : Sym2 (Cell g) → ℕ}
    (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (y : AlAsg d) (c : CopyAsg d)
    (hc : ∀ q k, copyVal d (c q) k = copyVal d (c q) k.rev) (q : Rect g) (k : Fin 4) (hk) :
    (build hd y c hc ⟨s(q.corner k, q.corner k.rev), hk⟩).val = copyVal d (c q) k := by
  have hn := corner_ne q k
  simp only [build]
  rw [dite_eq_right_of_eq_false (eq_false (not_aligned_of hn.1 hn.2))]
  simp only [Sym2.lift_mk, lval]
  rw [dite_eq_left_of_eq_true (eq_true hn), rectOf_corner, cornerIdx_corner]
  apply Nat.mod_eq_of_lt
  fin_cases k
  · exact (c q).1.2
  · exact (c q).2.1.2
  · show _ < d s(q.corner 2, q.corner 1)
    rw [Sym2.eq_swap]; exact (c q).2.2.1.2
  · show _ < d s(q.corner 3, q.corner 0)
    rw [Sym2.eq_swap]; exact (c q).2.2.2.2

theorem ZC_Tnat {g : ℕ} {d : Sym2 (Cell g) → ℕ} (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) :
    OVal.Eq (ZC hd Tnat) (gridGI d).Z := by
  intro R _ env
  simp only [ZC, GI.Z]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun x => (restrictAl x, copiesOf x)) ?_ _ _ ?_ ?_
  · intro x x' hxx
    simp only [Prod.mk.injEq] at hxx
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      have hb : b ≠ a := fun h => he (by rw [h]; rfl)
      have e1 := congrFun (view_copiesOf hd x a) ⟨b, hb⟩
      have e2 := congrFun (view_copiesOf hd x' a) ⟨b, hb⟩
      rw [hxx.1, hxx.2] at e1
      exact e1.symm.trans e2
  · rintro ⟨y, c⟩ hp
    by_cases hcons : ∀ q, copyVal d (c q) 0 = copyVal d (c q) 3 ∧
        copyVal d (c q) 1 = copyVal d (c q) 2
    · exfalso
      have hc : ∀ q k, copyVal d (c q) k = copyVal d (c q) k.rev := by
        intro q k
        fin_cases k
        · exact (hcons q).1
        · exact (hcons q).2
        · exact (hcons q).2.symm
        · exact (hcons q).1.symm
      apply hp
      refine ⟨build hd y c hc, ?_⟩
      simp only [Prod.mk.injEq]
      constructor
      · funext e
        simp only [restrictAl, build]
        rw [dite_eq_left_of_eq_true (eq_true e.2)]
      · funext q
        have b0 := build_corner hd y c hc q 0 (mk_not_isDiag (ne_of_fst_ne (corner_ne q 0).1))
        have b1 := build_corner hd y c hc q 1 (mk_not_isDiag (ne_of_fst_ne (corner_ne q 1).1))
        have c0 : (c q).1.val = (c q).2.2.2.val := (hcons q).1
        have c1 : (c q).2.1.val = (c q).2.2.1.val := (hcons q).2
        have b0' : (build hd y c hc ⟨s(q.corner 0, q.corner 3),
            mk_not_isDiag (ne_of_fst_ne (corner_ne q 0).1)⟩).val = (c q).1.val := b0
        have b1' : (build hd y c hc ⟨s(q.corner 1, q.corner 2),
            mk_not_isDiag (ne_of_fst_ne (corner_ne q 1).1)⟩).val = (c q).2.1.val := b1
        exact Prod.ext (Fin.ext b0') (Prod.ext (Fin.ext b1')
          (Prod.ext (Fin.ext (b1'.trans c1)) (Fin.ext (b0'.trans c0))))
    · push Not at hcons
      obtain ⟨q, hq⟩ := hcons
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ q)
      simp only [Tnat]
      split_ifs with h
      · exact absurd h.2 (hq h.1)
      · simp
  · intro x
    have hT : ∀ q, ((Tnat q (copyVal d (copiesOf x q) 0) (copyVal d (copiesOf x q) 1)
        (copyVal d (copiesOf x q) 2) (copyVal d (copiesOf x q) 3) : ℤ) : R) = 1 := by
      intro q; simp [Tnat, copyVal, copiesOf]
    simp only [hT, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr rfl fun a _ => ?_
    have h := view_copiesOf hd x a
    exact congrArg (fun z => env ⟨a, z⟩) h.symm

end RingCSP.Rcsp.Grid
