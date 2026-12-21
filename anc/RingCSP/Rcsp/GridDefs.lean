module

public import RingCSP.Rcsp.GI

/-!
# Definitions for the amplification step: grid, copies, expansion (paper `lem:amplify`)

The constraints of a normal-form instance with `g²` constraints are the cells `Fin g × Fin g`
of a grid (`gridGI`). Two cells are *aligned* if they share a row or a column; otherwise they are
the diagonal of exactly one rectangle `q` (`rectOf`). The copies of the two diagonal variables of
`q` are `x, y, u, v` at the corners `a₁, a₂, a₃, a₄` (corner indices `0, 1, 2, 3`).

* `ZC d hd P`: the partition function after copying every diagonal variable, with an integer
  *piece* `P q x y u v` on the four copies of each rectangle (Step 1 of the proof of
  `lem:amplify`; with `P = Tnat` this is the original partition function).
* `expGI d hd o r Lf Rf`: the graph instance after splitting every piece across a cut. For
  `o = true` (row cut) the left constraint of `q` sees `x, y` and the right one `u, v`; for
  `o = false` (column cut) the left one sees `x, u` and the right one `y, v`. The left and
  right constraints share a label variable with domain `Fin (r q)`. Their functions are the
  integers `Lf q · · ℓ` and `Rf q · · ℓ`; arguments are values as natural numbers.
* `rowMap o`: the map that merges rows (`o = true`) or columns (`o = false`).
-/

@[expose] public section

namespace RingCSP.Rcsp.Grid

open GI

variable (g : ℕ)

/-- The cells of the grid. -/
abbrev Cell : Type := Fin g × Fin g

/-- Rectangles `{i,i'} × {j,j'}` with `i < i'` and `j < j'`, stored as `((i, i'), (j, j'))`. -/
abbrev Rect : Type := {q : (Fin g × Fin g) × (Fin g × Fin g) // q.1.1 < q.1.2 ∧ q.2.1 < q.2.2}

variable {g}

namespace Rect

def i (q : Rect g) : Fin g := q.1.1.1
def i' (q : Rect g) : Fin g := q.1.1.2
def j (q : Rect g) : Fin g := q.1.2.1
def j' (q : Rect g) : Fin g := q.1.2.2

/-- The corners `a₁ = (i,j)`, `a₂ = (i,j')`, `a₃ = (i',j)`, `a₄ = (i',j')`, indexed `0, …, 3`. -/
def corner (q : Rect g) (k : Fin 4) : Cell g :=
  ![(q.i, q.j), (q.i, q.j'), (q.i', q.j), (q.i', q.j')] k

end Rect

/-- An edge between two distinct cells in the same row or the same column. -/
def AlignedE (e : Sym2 (Cell g)) : Prop :=
  ¬ e.IsDiag ∧ ((e.map Prod.fst).IsDiag ∨ (e.map Prod.snd).IsDiag)

instance : DecidablePred (AlignedE (g := g)) := fun e => by unfold AlignedE; infer_instance

theorem mk_not_isDiag {α : Type} {a b : α} (h : b ≠ a) : ¬ (s(a, b) : Sym2 α).IsDiag := by
  rw [Sym2.mk_isDiag_iff]; exact fun h' => h h'.symm

theorem fst_ne_of_not_aligned {a b : Cell g} (hab : b ≠ a) (h : ¬ AlignedE s(a, b)) :
    a.1 ≠ b.1 := by
  intro h1
  apply h
  refine ⟨mk_not_isDiag hab, Or.inl ?_⟩
  simp [Sym2.map_mk, h1]

theorem snd_ne_of_not_aligned {a b : Cell g} (hab : b ≠ a) (h : ¬ AlignedE s(a, b)) :
    a.2 ≠ b.2 := by
  intro h2
  apply h
  refine ⟨mk_not_isDiag hab, Or.inr ?_⟩
  simp [Sym2.map_mk, h2]

/-- The rectangle of which two diagonal cells are a diagonal. -/
def rectOf (a b : Cell g) (h1 : a.1 ≠ b.1) (h2 : a.2 ≠ b.2) : Rect g :=
  ⟨((min a.1 b.1, max a.1 b.1), (min a.2 b.2, max a.2 b.2)), min_lt_max.2 h1, min_lt_max.2 h2⟩

/-- The index of the corner `a` of `q` (meaningful when `a` is a corner of `q`). -/
def cornerIdx (q : Rect g) (a : Cell g) : Fin 4 :=
  if a.1 = q.i then (if a.2 = q.j then 0 else 1) else (if a.2 = q.j then 2 else 3)

variable (d : Sym2 (Cell g) → ℕ)

/-- The oracles of the grid instance (cells and the values of their edges). -/
abbrev GO : Type := (a : Cell g) × ((b : {b : Cell g // b ≠ a}) → Fin (d s(a, b.1)))

/-- The normal-form instance on the grid, with edge domains `Fin (d e)`. -/
def gridGI : GI (GO d) where
  ι := Cell g
  D e := Fin (d e)
  F a z := OVal.ev ⟨a, z⟩

/-- Domain size of the diagonal `{a₁, a₄}` of `q` (copies `x` and `v`). -/
def d1 (q : Rect g) : ℕ := d s(q.corner 0, q.corner 3)
/-- Domain size of the diagonal `{a₂, a₃}` of `q` (copies `y` and `u`). -/
def d2 (q : Rect g) : ℕ := d s(q.corner 1, q.corner 2)

/-- Assignments to the aligned edges. -/
abbrev AlAsg : Type := (e : {e : Sym2 (Cell g) // AlignedE e}) → Fin (d e.1)

/-- The copies `(x, y, u, v)` of the diagonal variables of `q`. -/
abbrev Copies (q : Rect g) : Type := Fin (d1 d q) × Fin (d2 d q) × Fin (d2 d q) × Fin (d1 d q)

/-- Assignments to all copies. -/
abbrev CopyAsg : Type := (q : Rect g) → Copies d q

/-- The value (as a natural number) of the copy at corner `k`. -/
def copyVal {q : Rect g} (c : Copies d q) (k : Fin 4) : ℕ :=
  ![c.1.val, c.2.1.val, c.2.2.1.val, c.2.2.2.val] k

/-- Integer pieces on the four copies of each rectangle, as functions of their values. -/
abbrev Pieces (g : ℕ) : Type := Rect g → ℕ → ℕ → ℕ → ℕ → ℤ

/-- The equality test `𝟙[x = v] 𝟙[y = u]`. -/
def Tnat : Pieces g := fun _ x y u v => if x = v ∧ y = u then 1 else 0

variable {d}

/-- What cell `a` sees after copying: aligned edges from `y`, and for a diagonal neighbour `b`
its own copy in the rectangle of the diagonal `{a, b}`. -/
def view (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (y : AlAsg d) (c : CopyAsg d)
    (a : Cell g) : (b : {b : Cell g // b ≠ a}) → Fin (d s(a, b.1)) := fun b =>
  if h : AlignedE s(a, b.1) then y ⟨s(a, b.1), h⟩
  else
    ⟨copyVal d (c (rectOf a b.1 (fst_ne_of_not_aligned b.2 h) (snd_ne_of_not_aligned b.2 h)))
        (cornerIdx (rectOf a b.1 (fst_ne_of_not_aligned b.2 h) (snd_ne_of_not_aligned b.2 h)) a)
        % d s(a, b.1),
      Nat.mod_lt _ (hd _ (mk_not_isDiag b.2))⟩

/-- The partition function after copying the diagonal variables, with pieces `P`. -/
def ZC (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (P : Pieces g) : OVal (GO d) :=
  fun R _ env =>
    ∑ y : AlAsg d, ∑ c : CopyAsg d,
      (∏ a, env ⟨a, view hd y c a⟩) *
        ∏ q, ((P q (copyVal d (c q) 0) (copyVal d (c q) 1) (copyVal d (c q) 2)
          (copyVal d (c q) 3) : ℤ) : R)

/-! ### The expanded graph instance -/

/-- Vertices of the expanded instance: cells, left constraints, right constraints. -/
abbrev XV (g : ℕ) : Type := Cell g ⊕ Rect g ⊕ Rect g

/-- The corner, other than `a₁`, on the left side of the cut: `a₂` (rows) or `a₃` (columns). -/
def lk (o : Bool) : Fin 4 := if o then 1 else 2
/-- The corner, other than `a₄`, on the right side of the cut: `a₃` (rows) or `a₂` (columns). -/
def rk (o : Bool) : Fin 4 := if o then 2 else 1

variable (d)

/-- Domain size of the edge between cell `a` and the left constraint of `q`. -/
def cellL (o : Bool) (q : Rect g) (a : Cell g) : ℕ :=
  if a = q.corner 0 then d1 d q else if a = q.corner (lk o) then d2 d q else 1

/-- Domain size of the edge between cell `a` and the right constraint of `q`. -/
def cellR (o : Bool) (q : Rect g) (a : Cell g) : ℕ :=
  if a = q.corner 3 then d1 d q else if a = q.corner (rk o) then d2 d q else 1

/-- Domain sizes of the expanded instance, on ordered pairs. -/
def xsz (o : Bool) (r : Rect g → ℕ) : XV g → XV g → ℕ
  | .inl a, .inl b => if AlignedE s(a, b) then d s(a, b) else 1
  | .inl a, .inr (.inl q) => cellL d o q a
  | .inr (.inl q), .inl a => cellL d o q a
  | .inl a, .inr (.inr q) => cellR d o q a
  | .inr (.inr q), .inl a => cellR d o q a
  | .inr (.inl q), .inr (.inr q') => if q = q' then r q else 1
  | .inr (.inr q'), .inr (.inl q) => if q = q' then r q else 1
  | .inr (.inl _), .inr (.inl _) => 1
  | .inr (.inr _), .inr (.inr _) => 1

theorem xsz_comm (o : Bool) (r : Rect g → ℕ) (a b : XV g) : xsz d o r a b = xsz d o r b a := by
  rcases a with a | q | q <;> rcases b with b | q' | q' <;> simp only [xsz]
  · rw [Sym2.eq_swap]

/-- Domain sizes of the expanded instance, on unordered pairs. -/
def xd (o : Bool) (r : Rect g → ℕ) : Sym2 (XV g) → ℕ := Sym2.lift ⟨xsz d o r, xsz_comm d o r⟩

variable {d}

theorem inr_inl_ne_inl {q : Rect g} {a : Cell g} :
    (Sum.inr (Sum.inl q) : XV g) ≠ Sum.inl a := Sum.inr_ne_inl
theorem inl_ne_inr_inl {q : Rect g} {a : Cell g} :
    (Sum.inl a : XV g) ≠ Sum.inr (Sum.inl q) := Sum.inl_ne_inr
theorem inr_inr_ne_inl {q : Rect g} {a : Cell g} :
    (Sum.inr (Sum.inr q) : XV g) ≠ Sum.inl a := Sum.inr_ne_inl
theorem inl_ne_inr_inr {q : Rect g} {a : Cell g} :
    (Sum.inl a : XV g) ≠ Sum.inr (Sum.inr q) := Sum.inl_ne_inr
theorem inr_inr_ne_inr_inl {q q' : Rect g} :
    (Sum.inr (Sum.inr q) : XV g) ≠ Sum.inr (Sum.inl q') := by simp
theorem inr_inl_ne_inr_inr {q q' : Rect g} :
    (Sum.inr (Sum.inl q) : XV g) ≠ Sum.inr (Sum.inr q') := by simp
theorem inl_ne_inl {a b : Cell g} (h : b ≠ a) : (Sum.inl b : XV g) ≠ Sum.inl a :=
  fun h' => h (Sum.inl_injective h')

section Exp

variable (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (o : Bool) (r : Rect g → ℕ)

/-- The function of cell `a` in the expanded instance: the original oracle, fed with aligned
edges and with the copies held by the left or right constraint of the diagonal's rectangle. -/
def Fcell (a : Cell g)
    (z : (b : {b : XV g // b ≠ Sum.inl a}) → Fin (xd d o r s(Sum.inl a, b.1))) : OVal (GO d) :=
  OVal.ev ⟨a, fun b =>
    if h : AlignedE s(a, b.1) then
      ⟨(z ⟨Sum.inl b.1, inl_ne_inl b.2⟩).val % d s(a, b.1),
        Nat.mod_lt _ (hd _ (mk_not_isDiag b.2))⟩
    else
      ⟨(let q := rectOf a b.1 (fst_ne_of_not_aligned b.2 h) (snd_ne_of_not_aligned b.2 h)
        if cornerIdx q a = 0 ∨ cornerIdx q a = lk o then
          (z ⟨Sum.inr (Sum.inl q), inr_inl_ne_inl⟩).val
        else (z ⟨Sum.inr (Sum.inr q), inr_inr_ne_inl⟩).val) % d s(a, b.1),
        Nat.mod_lt _ (hd _ (mk_not_isDiag b.2))⟩⟩

/-- The function of the left constraint of `q`: `Lf q (copy at a₁) (copy at corner lk) ℓ`. -/
def FL (Lf : Rect g → ℕ → ℕ → ℕ → ℤ) (q : Rect g)
    (z : (b : {b : XV g // b ≠ Sum.inr (Sum.inl q)}) →
      Fin (xd d o r s(Sum.inr (Sum.inl q), b.1))) : OVal (GO d) :=
  OVal.intC (Lf q (z ⟨Sum.inl (q.corner 0), inl_ne_inr_inl⟩).val
    (z ⟨Sum.inl (q.corner (lk o)), inl_ne_inr_inl⟩).val
    (z ⟨Sum.inr (Sum.inr q), inr_inr_ne_inr_inl⟩).val)

/-- The function of the right constraint of `q`: `Rf q (copy at corner rk) (copy at a₄) ℓ`. -/
def FR (Rf : Rect g → ℕ → ℕ → ℕ → ℤ) (q : Rect g)
    (z : (b : {b : XV g // b ≠ Sum.inr (Sum.inr q)}) →
      Fin (xd d o r s(Sum.inr (Sum.inr q), b.1))) : OVal (GO d) :=
  OVal.intC (Rf q (z ⟨Sum.inl (q.corner (rk o)), inl_ne_inr_inr⟩).val
    (z ⟨Sum.inl (q.corner 3), inl_ne_inr_inr⟩).val
    (z ⟨Sum.inr (Sum.inl q), inr_inl_ne_inr_inr⟩).val)

/-- The expanded instance: cells, and for every rectangle a left and a right constraint sharing
a label with domain `Fin (r q)`. -/
def expGI (Lf Rf : Rect g → ℕ → ℕ → ℕ → ℤ) : GI (GO d) where
  ι := XV g
  D e := Fin (xd d o r e)
  F v := match v with
    | .inl a => Fcell hd o r a
    | .inr (.inl q) => FL o r Lf q
    | .inr (.inr q) => FR o r Rf q

end Exp

/-- `P` splits across the cut `o` with labels `ℓ < r q` and functions `Lf`, `Rf`, at all values
of the copies in range. -/
def Decomp (d : Sym2 (Cell g) → ℕ) (o : Bool) (r : Rect g → ℕ) (Lf Rf : Rect g → ℕ → ℕ → ℕ → ℤ) (P : Pieces g) : Prop :=
  ∀ q x y u v, x < d1 d q → y < d2 d q → u < d2 d q → v < d1 d q →
    P q x y u v = ∑ ℓ ∈ Finset.range (r q),
      (if o then Lf q x y ℓ * Rf q u v ℓ else Lf q x u ℓ * Rf q y v ℓ)

/-- The line of a cell: its row (`o = true`) or its column (`o = false`). -/
def lineOf (o : Bool) (a : Cell g) : Fin g := if o then a.1 else a.2

/-- Merging along lines: cells to their line, left constraints to the first line of the
rectangle and right constraints to the second. -/
def rowMap (o : Bool) : XV g → Fin g
  | .inl a => lineOf o a
  | .inr (.inl q) => if o then q.i else q.j
  | .inr (.inr q) => if o then q.i' else q.j'

/-- The rectangles whose two lines (rows if `o`, columns otherwise) are `A` and `B`. -/
def linesRects (o : Bool) (A B : Fin g) : Finset (Rect g) :=
  Finset.univ.filter fun q => (if o then (q.i, q.i') else (q.j, q.j')) = (min A B, max A B)

end RingCSP.Rcsp.Grid
