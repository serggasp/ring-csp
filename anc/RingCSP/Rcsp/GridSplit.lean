module

public import RingCSP.Rcsp.GridDefs

@[expose] public section

namespace RingCSP.Rcsp.Grid

variable {g : ℕ} {d : Sym2 (Cell g) → ℕ} (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e)

/-! ### Helper definitions

The expanded assignments are indexed by the edges of `XV g`; the assignments of the original
instance are the triples (aligned values, copies, labels). -/

/-- Assignments to all edges of the expanded instance, as `Fin` values. -/
abbrev XAsg (d : Sym2 (Cell g) → ℕ) (o : Bool) (r : Rect g → ℕ) : Type :=
  (e : {e : Sym2 (XV g) // ¬ e.IsDiag}) → Fin (xd d o r e.1)

/-- Label assignments. -/
abbrev LabAsg (r : Rect g → ℕ) : Type := (q : Rect g) → Fin (r q)

/-- The vertex of the left or right constraint that carries copy index `k` of `q`. -/
private def spSide (o : Bool) (q : Rect g) (k : Fin 4) : XV g :=
  if k = 0 ∨ k = lk o then Sum.inr (Sum.inl q) else Sum.inr (Sum.inr q)

private def spCell (y : AlAsg d) (a b : Cell g) : ℕ :=
  if h : AlignedE s(a, b) then (y ⟨s(a, b), h⟩).val else 0

private def spLeft (o : Bool) (c : CopyAsg d) (q : Rect g) (a : Cell g) : ℕ :=
  if a = q.corner 0 then copyVal d (c q) 0
  else if a = q.corner (lk o) then copyVal d (c q) (lk o) else 0

private def spRight (o : Bool) (c : CopyAsg d) (q : Rect g) (a : Cell g) : ℕ :=
  if a = q.corner 3 then copyVal d (c q) 3
  else if a = q.corner (rk o) then copyVal d (c q) (rk o) else 0

private def spLab {r : Rect g → ℕ} (ℓ : LabAsg r) (q q' : Rect g) : ℕ :=
  if q = q' then (ℓ q).val else 0

/-- The value on an ordered pair of vertices of the expanded instance, read from a triple. -/
private def spRecF {r : Rect g → ℕ} (o : Bool) (y : AlAsg d) (c : CopyAsg d) (ℓ : LabAsg r) :
    XV g → XV g → ℕ
  | .inl a, .inl b => spCell y a b
  | .inl a, .inr (.inl q) => spLeft o c q a
  | .inl a, .inr (.inr q) => spRight o c q a
  | .inr (.inl q), .inl a => spLeft o c q a
  | .inr (.inr q), .inl a => spRight o c q a
  | .inr (.inl _), .inr (.inl _) => 0
  | .inr (.inl q), .inr (.inr q') => spLab ℓ q q'
  | .inr (.inr q'), .inr (.inl q) => spLab ℓ q q'
  | .inr (.inr _), .inr (.inr _) => 0

private theorem spRecF_symm {r : Rect g → ℕ} (o : Bool) (y : AlAsg d) (c : CopyAsg d)
    (ℓ : LabAsg r) (a b : XV g) : spRecF o y c ℓ a b = spRecF o y c ℓ b a := by
  rcases a with a | q | q <;> rcases b with b | q' | q' <;>
    first
    | rfl
    | (simp only [spRecF, spCell]; rw [Sym2.eq_swap])

private def spRecN {r : Rect g → ℕ} (o : Bool) (y : AlAsg d) (c : CopyAsg d) (ℓ : LabAsg r) :
    Sym2 (XV g) → ℕ :=
  Sym2.lift ⟨spRecF o y c ℓ, spRecF_symm o y c ℓ⟩

private theorem cp_lt0 (c : CopyAsg d) (q : Rect g) : copyVal d (c q) 0 < d1 d q := by
  simp [copyVal]

private theorem cp_lt1 (c : CopyAsg d) (q : Rect g) : copyVal d (c q) 1 < d2 d q := by
  simp [copyVal]

private theorem cp_lt2 (c : CopyAsg d) (q : Rect g) : copyVal d (c q) 2 < d2 d q := by
  simp [copyVal]

private theorem cp_lt3 (c : CopyAsg d) (q : Rect g) : copyVal d (c q) 3 < d1 d q := by
  simp [copyVal]

private theorem cp_lk (o : Bool) (c : CopyAsg d) (q : Rect g) :
    copyVal d (c q) (lk o) < d2 d q := by
  cases o
  · exact cp_lt2 c q
  · exact cp_lt1 c q

private theorem cp_rk (o : Bool) (c : CopyAsg d) (q : Rect g) :
    copyVal d (c q) (rk o) < d2 d q := by
  cases o
  · exact cp_lt1 c q
  · exact cp_lt2 c q

private theorem spRecF_lt {r : Rect g → ℕ} (o : Bool) (y : AlAsg d) (c : CopyAsg d)
    (ℓ : LabAsg r) (a b : XV g) (hab : a ≠ b) : spRecF o y c ℓ a b < xsz d o r a b := by
  have hL : ∀ (a : Cell g) (q : Rect g),
      spRecF o y c ℓ (.inl a) (.inr (.inl q)) < xsz d o r (.inl a) (.inr (.inl q)) := by
    intro a q
    simp only [spRecF, spLeft, xsz, cellL]
    split_ifs <;> first | exact cp_lt0 c q | exact cp_lk o c q | norm_num
  have hR : ∀ (a : Cell g) (q : Rect g),
      spRecF o y c ℓ (.inl a) (.inr (.inr q)) < xsz d o r (.inl a) (.inr (.inr q)) := by
    intro a q
    simp only [spRecF, spRight, xsz, cellR]
    split_ifs <;> first | exact cp_lt3 c q | exact cp_rk o c q | norm_num
  rcases a with a | q | q <;> rcases b with b | q' | q'
  · simp only [spRecF, spCell, xsz]
    split_ifs with h
    · exact (y _).isLt
    · norm_num
  · exact hL a q'
  · exact hR a q'
  · rw [spRecF_symm, xsz_comm]; exact hL b q
  · simp [spRecF, xsz]
  · simp only [spRecF, spLab, xsz]
    split_ifs with h
    · subst h; exact (ℓ _).isLt
    · norm_num
  · rw [spRecF_symm, xsz_comm]; exact hR b q
  · simp only [spRecF, spLab, xsz]
    split_ifs with h
    · subst h; exact (ℓ _).isLt
    · norm_num
  · simp [spRecF, xsz]

private theorem spRecN_lt {r : Rect g → ℕ} (o : Bool) (y : AlAsg d) (c : CopyAsg d)
    (ℓ : LabAsg r) (e : Sym2 (XV g)) (he : ¬ e.IsDiag) : spRecN o y c ℓ e < xd d o r e := by
  revert he
  refine Sym2.inductionOn e (fun a b => ?_)
  intro he
  exact spRecF_lt o y c ℓ a b (fun h => he (Sym2.mk_isDiag_iff.2 h))

/-- Reading an assignment of the expanded instance at a non-diagonal pair. -/
private def spGe {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (e : Sym2 (XV g)) : ℕ :=
  if h : ¬ e.IsDiag then (x ⟨e, h⟩).val else 0

private theorem spGe_dif {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (e : Sym2 (XV g))
    (he : ¬ e.IsDiag) : spGe x e = (x ⟨e, he⟩).val := by
  unfold spGe; rw [dif_pos he]

private theorem spGe_lt {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (e : Sym2 (XV g))
    (he : ¬ e.IsDiag) : spGe x e < xd d o r e := by
  rw [spGe_dif x e he]; exact (x ⟨e, he⟩).isLt

private theorem spGe_zero {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (e : Sym2 (XV g))
    (h1 : xd d o r e = 1) : spGe x e = 0 := by
  by_cases he : ¬ e.IsDiag
  · have := spGe_lt x e he; omega
  · unfold spGe; rw [dif_neg he]

private theorem alg_nd {e : Sym2 (Cell g)} (h : AlignedE e) : ¬ e.IsDiag := by
  unfold AlignedE at h; exact h.1

private theorem notDiag_map_inl (e : Sym2 (Cell g)) :
    ¬ e.IsDiag → ¬ (Sym2.map (Sum.inl : Cell g → XV g) e).IsDiag := by
  refine Sym2.inductionOn e (fun a b => ?_)
  intro h h'
  rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at h'
  exact h (Sym2.mk_isDiag_iff.2 (Sum.inl_injective h'))

private theorem xd_map_inl (o : Bool) (r : Rect g → ℕ) (e : Sym2 (Cell g)) :
    AlignedE e → xd d o r (Sym2.map (Sum.inl : Cell g → XV g) e) = d e := by
  refine Sym2.inductionOn e (fun a b => ?_)
  intro h
  simp [xd, xsz, h]

/-- The aligned values, read from an assignment. -/
private def spReadY {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r)
    (e : {e : Sym2 (Cell g) // AlignedE e}) : Fin (d e.1) :=
  ⟨spGe x (Sym2.map (Sum.inl : Cell g → XV g) e.1), by
    have h1 := spGe_lt x (Sym2.map (Sum.inl : Cell g → XV g) e.1)
      (notDiag_map_inl e.1 (alg_nd e.2))
    rwa [xd_map_inl o r e.1 e.2] at h1⟩

private theorem spSide_nd (o : Bool) (q : Rect g) (k : Fin 4) (c : Cell g) :
    ¬ (s(Sum.inl c, spSide o q k) : Sym2 (XV g)).IsDiag := by
  rw [Sym2.mk_isDiag_iff]; unfold spSide; split_ifs <;> simp

/-- The value of copy `k` of `q`, read from an assignment. -/
private def spCp {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (q : Rect g) (k : Fin 4) : ℕ :=
  spGe x s(Sum.inl (q.corner k), spSide o q k)

private theorem spCp_lt_of {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (q : Rect g) (k : Fin 4)
    (n : ℕ) (hn : xd d o r s(Sum.inl (q.corner k), spSide o q k) = n) : spCp x q k < n := by
  have h := spGe_lt x s(Sum.inl (q.corner k), spSide o q k) (spSide_nd o q k _)
  unfold spCp; rw [← hn]; exact h

private theorem corner_eq_iff (q : Rect g) (k k' : Fin 4) :
    q.corner k = q.corner k' ↔ k = k' := by
  have hi : q.i ≠ q.i' := ne_of_lt q.2.1
  have hj : q.j ≠ q.j' := ne_of_lt q.2.2
  fin_cases k <;> fin_cases k' <;> simp [Rect.corner, hi, hj, hi.symm, hj.symm]

private theorem spCp_lt0 {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (q : Rect g) :
    spCp x q 0 < d1 d q :=
  spCp_lt_of x q 0 _ (by cases o <;> simp [xd, xsz, spSide, cellL, cellR, lk, rk, corner_eq_iff])

private theorem spCp_lt1 {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (q : Rect g) :
    spCp x q 1 < d2 d q :=
  spCp_lt_of x q 1 _ (by cases o <;> simp [xd, xsz, spSide, cellL, cellR, lk, rk, corner_eq_iff])

private theorem spCp_lt2 {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (q : Rect g) :
    spCp x q 2 < d2 d q :=
  spCp_lt_of x q 2 _ (by cases o <;> simp [xd, xsz, spSide, cellL, cellR, lk, rk, corner_eq_iff])

private theorem spCp_lt3 {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (q : Rect g) :
    spCp x q 3 < d1 d q :=
  spCp_lt_of x q 3 _ (by cases o <;> simp [xd, xsz, spSide, cellL, cellR, lk, rk, corner_eq_iff])

/-- The copies, read from an assignment. -/
private def spReadC {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (q : Rect g) : Copies d q :=
  (⟨spCp x q 0, spCp_lt0 x q⟩, ⟨spCp x q 1, spCp_lt1 x q⟩,
    ⟨spCp x q 2, spCp_lt2 x q⟩, ⟨spCp x q 3, spCp_lt3 x q⟩)

/-- The label of `q`, read from an assignment. -/
private def spReadL {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (q : Rect g) : Fin (r q) :=
  ⟨spGe x s(Sum.inr (Sum.inl q), Sum.inr (Sum.inr q)), by
    have h := spGe_lt x s(Sum.inr (Sum.inl q), Sum.inr (Sum.inr q))
      (by simp [Sym2.mk_isDiag_iff])
    simpa [xd, xsz] using h⟩

private def spRead {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) : AlAsg d × CopyAsg d × LabAsg r :=
  (spReadY x, fun q => spReadC x q, fun q => spReadL x q)

/-- The assignment of the expanded instance built from a triple. -/
private def spA {r : Rect g → ℕ} (o : Bool) (t : AlAsg d × CopyAsg d × LabAsg r) : XAsg d o r :=
  fun e => (⟨spRecN o t.1 t.2.1 t.2.2 e.1, spRecN_lt o t.1 t.2.1 t.2.2 e.1 e.2⟩ : Fin (xd d o r e.1))

private theorem spA_val {r : Rect g → ℕ} (o : Bool) (t : AlAsg d × CopyAsg d × LabAsg r)
    (e : Sym2 (XV g)) (he : ¬ e.IsDiag) :
    (spA o t ⟨e, he⟩).val = spRecN o t.1 t.2.1 t.2.2 e := rfl

private theorem spLeft_eq (o : Bool) (c : CopyAsg d) (q : Rect g) (a : Cell g) (k : Fin 4)
    (ha : a = q.corner k) (hk : k = 0 ∨ k = lk o) : spLeft o c q a = copyVal d (c q) k := by
  subst ha
  cases o <;> fin_cases k <;> simp_all [spLeft, lk, rk, corner_eq_iff]

private theorem spRight_eq (o : Bool) (c : CopyAsg d) (q : Rect g) (a : Cell g) (k : Fin 4)
    (ha : a = q.corner k) (hk : ¬ (k = 0 ∨ k = lk o)) : spRight o c q a = copyVal d (c q) k := by
  subst ha
  cases o <;> fin_cases k <;> simp_all [spRight, lk, rk, corner_eq_iff]

private theorem spRecF_side {r : Rect g → ℕ} (o : Bool) (y : AlAsg d) (c : CopyAsg d)
    (ℓ : LabAsg r) (q : Rect g) (k : Fin 4) :
    spRecF o y c ℓ (Sum.inl (q.corner k)) (spSide o q k) = copyVal d (c q) k := by
  unfold spSide
  split_ifs with hk
  · exact spLeft_eq o c q _ k rfl hk
  · exact spRight_eq o c q _ k rfl hk

private theorem spCp_eq {r : Rect g → ℕ} (o : Bool) (t : AlAsg d × CopyAsg d × LabAsg r)
    (q : Rect g) (k : Fin 4) : spCp (spA o t) q k = copyVal d (t.2.1 q) k := by
  unfold spCp
  rw [spGe_dif _ _ (spSide_nd o q k _)]
  exact spRecF_side o t.1 t.2.1 t.2.2 q k

private theorem copyVal_spReadC {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (q : Rect g)
    (k : Fin 4) : copyVal d (spReadC x q) k = spCp x q k := by
  fin_cases k <;> rfl

private theorem spLeft_read {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (q : Rect g) (a : Cell g) :
    spLeft o (fun q => spReadC x q) q a = spGe x s(Sum.inl a, Sum.inr (Sum.inl q)) := by
  unfold spLeft
  split_ifs with h0 h1
  · subst h0
    have hs : spSide o q 0 = Sum.inr (Sum.inl q) := by simp [spSide]
    show spCp x q 0 = _
    unfold spCp; rw [hs]
  · subst h1
    have hs : spSide o q (lk o) = Sum.inr (Sum.inl q) := by simp [spSide]
    rw [copyVal_spReadC]
    unfold spCp; rw [hs]
  · refine (spGe_zero x _ ?_).symm
    simp [xd, xsz, cellL, h0, h1]

private theorem spRight_read {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (q : Rect g) (a : Cell g) :
    spRight o (fun q => spReadC x q) q a = spGe x s(Sum.inl a, Sum.inr (Sum.inr q)) := by
  unfold spRight
  split_ifs with h0 h1
  · subst h0
    have hs : spSide o q 3 = Sum.inr (Sum.inr q) := by
      cases o <;> simp [spSide, lk]
    show spCp x q 3 = _
    unfold spCp; rw [hs]
  · subst h1
    have hs : spSide o q (rk o) = Sum.inr (Sum.inr q) := by
      cases o <;> simp [spSide, lk, rk]
    rw [copyVal_spReadC]
    unfold spCp; rw [hs]
  · refine (spGe_zero x _ ?_).symm
    simp [xd, xsz, cellR, h0, h1]

private theorem spCell_read {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (a b : Cell g) :
    spCell (spReadY x) a b = spGe x s(Sum.inl a, Sum.inl b) := by
  unfold spCell
  split_ifs with h
  · show spGe x (Sym2.map (Sum.inl : Cell g → XV g) s(a, b)) = _
    rfl
  · refine (spGe_zero x _ ?_).symm
    simp [xd, xsz, h]

private theorem spLab_read {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (q q' : Rect g) :
    spLab (spReadL x) q q' = spGe x s(Sum.inr (Sum.inl q), Sum.inr (Sum.inr q')) := by
  unfold spLab
  split_ifs with h
  · subst h; rfl
  · refine (spGe_zero x _ ?_).symm
    simp [xd, xsz, h]

private theorem spRecF_read {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (a b : XV g) :
    spRecF o (spReadY x) (fun q => spReadC x q) (fun q => spReadL x q) a b
      = spGe x s(a, b) := by
  rcases a with a | q | q <;> rcases b with b | q' | q'
  · exact spCell_read x a b
  · exact spLeft_read x q' a
  · exact spRight_read x q' a
  · show spLeft o (fun q => spReadC x q) q b = _
    rw [spLeft_read, Sym2.eq_swap]
  · exact (spGe_zero x _ (by simp [xd, xsz])).symm
  · exact spLab_read x q q'
  · show spRight o (fun q => spReadC x q) q b = _
    rw [spRight_read, Sym2.eq_swap]
  · show spLab (spReadL x) q' q = _
    rw [spLab_read, Sym2.eq_swap]
  · exact (spGe_zero x _ (by simp [xd, xsz])).symm

private theorem spRecN_read {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) (e : Sym2 (XV g))
    (he : ¬ e.IsDiag) :
    spRecN o (spReadY x) (fun q => spReadC x q) (fun q => spReadL x q) e = spGe x e := by
  revert he
  refine Sym2.inductionOn e (fun a b => ?_)
  intro he
  exact spRecF_read x a b

private theorem spA_spRead {r : Rect g → ℕ} {o : Bool} (x : XAsg d o r) :
    spA o (spRead x) = x := by
  funext e
  apply Fin.ext
  show spRecN o (spReadY x) (fun q => spReadC x q) (fun q => spReadL x q) e.1 = _
  rw [spRecN_read x e.1 e.2, spGe_dif x e.1 e.2]

private theorem spRead_spA {r : Rect g → ℕ} (o : Bool) (t : AlAsg d × CopyAsg d × LabAsg r) :
    spRead (spA o t) = t := by
  have hY : ∀ (e : Sym2 (Cell g)) (he : AlignedE e),
      spGe (spA o t) (Sym2.map (Sum.inl : Cell g → XV g) e) = (t.1 ⟨e, he⟩).val := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf a b =>
      rw [spGe_dif _ _ (notDiag_map_inl _ (alg_nd he))]
      show spCell t.1 a b = _
      unfold spCell; rw [dif_pos he]
  have hC : spReadC (spA o t) = t.2.1 := by
    funext q
    exact Prod.ext (Fin.ext (spCp_eq o t q 0)) (Prod.ext (Fin.ext (spCp_eq o t q 1))
      (Prod.ext (Fin.ext (spCp_eq o t q 2)) (Fin.ext (spCp_eq o t q 3))))
  have hL : (fun q => spReadL (spA o t) q) = t.2.2 := by
    funext q
    apply Fin.ext
    show spGe (spA o t) s(Sum.inr (Sum.inl q), Sum.inr (Sum.inr q)) = _
    rw [spGe_dif _ _ (by simp [Sym2.mk_isDiag_iff])]
    show spLab t.2.2 q q = _
    simp [spLab]
  have hYt : spReadY (spA o t) = t.1 := by
    funext e
    apply Fin.ext
    exact hY e.1 e.2
  show (spReadY (spA o t), (fun q => spReadC (spA o t) q), (fun q => spReadL (spA o t) q))
    = t
  rw [hYt]
  have hC' : (fun q => spReadC (spA o t) q) = t.2.1 := hC
  rw [hC', hL]

private theorem spA_bij {r : Rect g → ℕ} (o : Bool) :
    Function.Bijective (spA (d := d) (r := r) o) :=
  ⟨Function.LeftInverse.injective (fun t => spRead_spA o t),
    fun x => ⟨spRead x, spA_spRead x⟩⟩

/-- The function `Lf`, `Rf` values of the expanded constraints, as a function of the label. -/
private def spG {R : Type} [CommRing R] (o : Bool)
    (Lf Rf : Rect g → ℕ → ℕ → ℕ → ℤ) (c : CopyAsg d) (q : Rect g) (j : ℕ) : R :=
  ((Lf q (copyVal d (c q) 0) (copyVal d (c q) (lk o)) j : ℤ) : R) *
    ((Rf q (copyVal d (c q) (rk o)) (copyVal d (c q) 3) j : ℤ) : R)

private theorem P_eq {R : Type} [CommRing R] {r : Rect g → ℕ} (o : Bool)
    (Lf Rf : Rect g → ℕ → ℕ → ℕ → ℤ) (P : Pieces g) (h : Decomp d o r Lf Rf P)
    (c : CopyAsg d) (q : Rect g) :
    ((P q (copyVal d (c q) 0) (copyVal d (c q) 1) (copyVal d (c q) 2) (copyVal d (c q) 3) : ℤ) : R)
      = ∑ j : Fin (r q), spG (R := R) o Lf Rf c q j.val := by
  rw [h q _ _ _ _ (cp_lt0 c q) (cp_lt1 c q) (cp_lt2 c q) (cp_lt3 c q), Int.cast_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  cases o <;> simp [spG, Int.cast_mul, lk, rk, copyVal]

private theorem spRecN_inl_left (o : Bool) (y : AlAsg d) (c : CopyAsg d) {r : Rect g → ℕ}
    (ℓ : LabAsg r) (a : Cell g) (q : Rect g) :
    spRecN o y c ℓ s(Sum.inl a, Sum.inr (Sum.inl q)) = spLeft o c q a := rfl

private theorem spRecN_inl_right (o : Bool) (y : AlAsg d) (c : CopyAsg d) {r : Rect g → ℕ}
    (ℓ : LabAsg r) (a : Cell g) (q : Rect g) :
    spRecN o y c ℓ s(Sum.inl a, Sum.inr (Sum.inr q)) = spRight o c q a := rfl

private theorem spRecN_inl_inl (o : Bool) (y : AlAsg d) (c : CopyAsg d) {r : Rect g → ℕ}
    (ℓ : LabAsg r) (a b : Cell g) (h : AlignedE s(a, b)) :
    spRecN o y c ℓ s(Sum.inl a, Sum.inl b) = (y ⟨s(a, b), h⟩).val := by
  show spCell y a b = _
  unfold spCell; rw [dif_pos h]

private theorem corner_rectOf (a b : Cell g) (h1 : a.1 ≠ b.1) (h2 : a.2 ≠ b.2) :
    (rectOf a b h1 h2).corner (cornerIdx (rectOf a b h1 h2) a) = a := by
  rcases lt_or_gt_of_ne h1 with h1' | h1' <;> rcases lt_or_gt_of_ne h2 with h2' | h2' <;>
    simp [rectOf, cornerIdx, Rect.corner, Rect.i, Rect.i', Rect.j, Rect.j',
      min_eq_left, max_eq_right, min_eq_right, max_eq_left, h1'.le, h2'.le, h1'.ne, h2'.ne,
      h1'.ne', h2'.ne']

private theorem fcell_aux (o : Bool) (c : CopyAsg d) (q : Rect g) (a : Cell g) (k : Fin 4)
    (ha : a = q.corner k) :
    (if k = 0 ∨ k = lk o then spLeft o c q a else spRight o c q a) = copyVal d (c q) k := by
  split_ifs with hk
  · exact spLeft_eq o c q a k ha hk
  · exact spRight_eq o c q a k ha hk

/-- The expanded instance: values of the cell functions, as functions of the triple. -/
private theorem F_cell {R : Type} [CommRing R] (o : Bool) (r : Rect g → ℕ)
    (Lf Rf : Rect g → ℕ → ℕ → ℕ → ℤ) (y : AlAsg d) (c : CopyAsg d) (ℓ : LabAsg r)
    (env : GO d → R) (a : Cell g) :
    (expGI hd o r Lf Rf).F (Sum.inl a)
        ((expGI hd o r Lf Rf).nbr (spA o (y, c, ℓ)) (Sum.inl a)) R env
      = env ⟨a, view hd y c a⟩ := by
  simp only [expGI, Fcell, OVal.ev, GI.nbr]
  refine congrArg (fun F => env ⟨a, F⟩) ?_
  funext b
  unfold view
  by_cases hab : AlignedE s(a, b.1)
  · simp only [dif_pos hab]
    apply Fin.ext
    show (spA o (y, c, ℓ) ⟨s(Sum.inl a, Sum.inl b.1), _⟩).val % d s(a, b.1)
      = (y ⟨s(a, b.1), hab⟩).val
    rw [spA_val, spRecN_inl_inl o y c ℓ a b.1 hab]
    exact Nat.mod_eq_of_lt (y _).isLt
  · simp only [dif_neg hab]
    apply Fin.ext
    simp only [GI.nbr, spA_val, spRecN_inl_left, spRecN_inl_right]
    rw [fcell_aux o c _ a _
      (corner_rectOf a b.1 (fst_ne_of_not_aligned b.2 hab) (snd_ne_of_not_aligned b.2 hab)).symm]

private theorem F_left {R : Type} [CommRing R] (o : Bool) (r : Rect g → ℕ)
    (Lf Rf : Rect g → ℕ → ℕ → ℕ → ℤ) (y : AlAsg d) (c : CopyAsg d) (ℓ : LabAsg r)
    (env : GO d → R) (q : Rect g) :
    (expGI hd o r Lf Rf).F (Sum.inr (Sum.inl q))
        ((expGI hd o r Lf Rf).nbr (spA o (y, c, ℓ)) (Sum.inr (Sum.inl q))) R env
      = ((Lf q (copyVal d (c q) 0) (copyVal d (c q) (lk o)) (ℓ q).val : ℤ) : R) := by
  have hL0 : spRecN o y c ℓ s(Sum.inr (Sum.inl q), Sum.inl (q.corner 0))
      = copyVal d (c q) 0 := spLeft_eq o c q _ 0 rfl (Or.inl rfl)
  have hL1 : spRecN o y c ℓ s(Sum.inr (Sum.inl q), Sum.inl (q.corner (lk o)))
      = copyVal d (c q) (lk o) := spLeft_eq o c q _ (lk o) rfl (Or.inr rfl)
  have hLab : spRecN o y c ℓ s(Sum.inr (Sum.inl q), Sum.inr (Sum.inr q)) = (ℓ q).val := by
    show spLab ℓ q q = _; simp [spLab]
  simp only [expGI, FL, OVal.intC, GI.nbr, spA_val, hL0, hL1, hLab]

private theorem F_right {R : Type} [CommRing R] (o : Bool) (r : Rect g → ℕ)
    (Lf Rf : Rect g → ℕ → ℕ → ℕ → ℤ) (y : AlAsg d) (c : CopyAsg d) (ℓ : LabAsg r)
    (env : GO d → R) (q : Rect g) :
    (expGI hd o r Lf Rf).F (Sum.inr (Sum.inr q))
        ((expGI hd o r Lf Rf).nbr (spA o (y, c, ℓ)) (Sum.inr (Sum.inr q))) R env
      = ((Rf q (copyVal d (c q) (rk o)) (copyVal d (c q) 3) (ℓ q).val : ℤ) : R) := by
  have hR3 : spRecN o y c ℓ s(Sum.inr (Sum.inr q), Sum.inl (q.corner 3))
      = copyVal d (c q) 3 := spRight_eq o c q _ 3 rfl (by cases o <;> simp [lk])
  have hRk : spRecN o y c ℓ s(Sum.inr (Sum.inr q), Sum.inl (q.corner (rk o)))
      = copyVal d (c q) (rk o) := spRight_eq o c q _ (rk o) rfl (by cases o <;> simp [lk, rk])
  have hRlab : spRecN o y c ℓ s(Sum.inr (Sum.inr q), Sum.inr (Sum.inl q)) = (ℓ q).val := by
    show spLab ℓ q q = _; simp [spLab]
  simp only [expGI, FR, OVal.intC, GI.nbr, spA_val, hR3, hRk, hRlab]

private theorem summand {R : Type} [CommRing R] (o : Bool) (r : Rect g → ℕ)
    (Lf Rf : Rect g → ℕ → ℕ → ℕ → ℤ) (y : AlAsg d) (c : CopyAsg d) (ℓ : LabAsg r)
    (env : GO d → R) :
    ∏ v : XV g, (expGI hd o r Lf Rf).F v ((expGI hd o r Lf Rf).nbr (spA o (y, c, ℓ)) v) R env
      = (∏ a, env ⟨a, view hd y c a⟩) * ∏ q, spG (R := R) o Lf Rf c q (ℓ q).val := by
  simp only [Fintype.prod_sum_type]
  simp only [F_cell hd, F_left hd, F_right hd]
  rw [← Finset.prod_mul_distrib]
  simp only [spG]

/-- Paper `Splitting` / Step 2 of `lem:amplify`: splitting every piece across the cut `o`
gives the expanded graph instance, with the same partition function. -/
theorem Z_expGI (o : Bool) (r : Rect g → ℕ) (Lf Rf : Rect g → ℕ → ℕ → ℕ → ℤ) (P : Pieces g)
    (h : Decomp d o r Lf Rf P) : OVal.Eq (expGI hd o r Lf Rf).Z (ZC hd P) := by
  intro R _ env
  show (∑ x : (expGI hd o r Lf Rf).Asg,
      ∏ a, (expGI hd o r Lf Rf).F a ((expGI hd o r Lf Rf).nbr x a) R env)
    = ∑ y : AlAsg d, ∑ c : CopyAsg d, (∏ a, env ⟨a, view hd y c a⟩) *
        ∏ q, ((P q (copyVal d (c q) 0) (copyVal d (c q) 1) (copyVal d (c q) 2)
          (copyVal d (c q) 3) : ℤ) : R)
  rw [← Fintype.sum_bijective (ι := AlAsg d × CopyAsg d × LabAsg r)
    (κ := (expGI hd o r Lf Rf).Asg) (spA (d := d) (r := r) o) (spA_bij o)
    (fun t => ∏ a, (expGI hd o r Lf Rf).F a ((expGI hd o r Lf Rf).nbr (spA o t) a) R env)
    (fun x => ∏ a, (expGI hd o r Lf Rf).F a ((expGI hd o r Lf Rf).nbr x a) R env)
    (fun t => rfl)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => ?_
  refine (Finset.sum_congr rfl fun ℓ _ => summand hd o r Lf Rf y c ℓ env).trans ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.prod_congr rfl fun q _ => P_eq o Lf Rf P h c q, Finset.prod_univ_sum,
    Fintype.piFinset_univ]

end RingCSP.Rcsp.Grid
