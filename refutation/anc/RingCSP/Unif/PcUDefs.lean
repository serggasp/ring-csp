module

public import Mathlib
public import RingCSP.Rcsp.PiecesDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

/-! ### Partitions as lists -/

/-- Partitions of `n` with parts `≤ k`, as nonincreasing lists (fuel `f ≥ n` suffices). -/
def partsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, k =>
    if n = 0 then [[]]
    else (List.range (min n k)).flatMap fun i =>
      (partsAux f (n - (i + 1)) (i + 1)).map fun l => (i + 1) :: l

/-- The partitions of `n` as nonincreasing lists. -/
def partsL (n : ℕ) : List (List ℕ) := partsAux n n n

/-- The partition of `n` with parts `l` (the indiscrete partition if `l` is not one). -/
def toPart (n : ℕ) (l : List ℕ) : Nat.Partition n :=
  if h : (∀ i ∈ l, 0 < i) ∧ l.sum = n then
    ⟨(l : Multiset ℕ), fun hi => h.1 _ hi, by simpa using h.2⟩
  else Nat.Partition.indiscrete n

/-! ### The explicit enumeration of the pieces -/

/-- The partition `μ(x)` of `hch λ`. -/
noncomputable def muU (lam x : ℕ) : Nat.Partition (hch lam) :=
  toPart (hch lam) ((partsL (hch lam)).getD (x % (partsL (hch lam)).length) [])

/-- `a_x = Φ(f_x)`. -/
noncomputable def axU (lam x : ℕ) : V := Phi (dualF (hch lam) (muU lam x))

/-- `b_v = e_{μ(v)}`. -/
noncomputable def bvU (lam v : ℕ) : V := eP (muU lam v)

/-- The index pairs `(i, σ)`, `i ≤ 2h`, `σ ⊢ s + i` (row factorization). -/
def rowL (h : ℕ) (s : ℤ) : List (ℕ × List ℕ) :=
  (List.range (2 * h + 1)).flatMap fun i : ℕ =>
    if 0 ≤ s + (i : ℤ) then (partsL (s + (i : ℤ)).toNat).map fun σ => (i, σ) else []

/-- The index pairs `(i, σ)`, `i ≤ 2h`, `σ ⊢ 2h - s - i` (column factorization). -/
def colL (h : ℕ) (s : ℤ) : List (ℕ × List ℕ) :=
  (List.range (2 * h + 1)).flatMap fun i : ℕ =>
    if 0 ≤ 2 * (h : ℤ) - s - (i : ℤ) then (partsL (2 * (h : ℤ) - s - (i : ℤ)).toNat).map fun σ => (i, σ)
    else []

/-- The pieces `A_θ(x,y,u,v)` with the enumeration `muU`. -/
noncomputable def ApcU (lam θ x y u v : ℕ) : ℤ :=
  if x < 2 ^ lam ∧ y < 2 ^ lam ∧ u < 2 ^ lam ∧ v < 2 ^ lam then
    toZ (coordE (hch lam) (muU lam u) (Qs (axU lam x) (bvU lam v) (hch lam) (sθ lam θ) (bvU lam y)))
  else 0

/-- Row factor `(-1)^i coord_σ (a_x⟨i⟩[s-h+i] e_{μ(y)})`, `ℓ ↔ (i, σ)` through `rowL`. -/
noncomputable def frU (lam θ x y ℓ : ℕ) : ℤ :=
  if ℓ < (rowL (hch lam) (sθ lam θ)).length ∧ x < 2 ^ lam ∧ y < 2 ^ lam then
    (-1) ^ ((rowL (hch lam) (sθ lam θ)).getD ℓ (0, [])).1 *
      toZ (coordE (sθ lam θ + ((rowL (hch lam) (sθ lam θ)).getD ℓ (0, [])).1).toNat
        (toPart _ ((rowL (hch lam) (sθ lam θ)).getD ℓ (0, [])).2)
        (vop (abr (axU lam x) (hch lam) ((rowL (hch lam) (sθ lam θ)).getD ℓ (0, [])).1)
          (sθ lam θ - hch lam + ((rowL (hch lam) (sθ lam θ)).getD ℓ (0, [])).1) (bvU lam y)))
  else 0

/-- Row factor `coord_{μ(u)} (b_v[h-s-i] e_σ)`, `ℓ ↔ (i, σ)` through `rowL`. -/
noncomputable def hrU (lam θ u v ℓ : ℕ) : ℤ :=
  if ℓ < (rowL (hch lam) (sθ lam θ)).length ∧ u < 2 ^ lam ∧ v < 2 ^ lam then
    toZ (coordE (hch lam) (muU lam u)
      (vop (bvU lam v) ((hch lam : ℤ) - sθ lam θ - ((rowL (hch lam) (sθ lam θ)).getD ℓ (0, [])).1)
        (eP (toPart (sθ lam θ + ((rowL (hch lam) (sθ lam θ)).getD ℓ (0, [])).1).toNat
          ((rowL (hch lam) (sθ lam θ)).getD ℓ (0, [])).2))))
  else 0

/-- Column factor `(-1)^i coord_{μ(u)} (a_x⟨i⟩[s-h+i] e_σ)`, `ℓ ↔ (i, σ)` through `colL`. -/
noncomputable def fcU (lam θ x u ℓ : ℕ) : ℤ :=
  if ℓ < (colL (hch lam) (sθ lam θ)).length ∧ x < 2 ^ lam ∧ u < 2 ^ lam then
    (-1) ^ ((colL (hch lam) (sθ lam θ)).getD ℓ (0, [])).1 *
      toZ (coordE (hch lam) (muU lam u)
        (vop (abr (axU lam x) (hch lam) ((colL (hch lam) (sθ lam θ)).getD ℓ (0, [])).1)
          (sθ lam θ - hch lam + ((colL (hch lam) (sθ lam θ)).getD ℓ (0, [])).1)
          (eP (toPart (2 * (hch lam : ℤ) - sθ lam θ -
              ((colL (hch lam) (sθ lam θ)).getD ℓ (0, [])).1).toNat
            ((colL (hch lam) (sθ lam θ)).getD ℓ (0, [])).2))))
  else 0

/-- Column factor `coord_σ (b_v[h-s-i] e_{μ(y)})`, `ℓ ↔ (i, σ)` through `colL`. -/
noncomputable def hcU (lam θ y v ℓ : ℕ) : ℤ :=
  if ℓ < (colL (hch lam) (sθ lam θ)).length ∧ y < 2 ^ lam ∧ v < 2 ^ lam then
    toZ (coordE (2 * (hch lam : ℤ) - sθ lam θ -
          ((colL (hch lam) (sθ lam θ)).getD ℓ (0, [])).1).toNat
        (toPart _ ((colL (hch lam) (sθ lam θ)).getD ℓ (0, [])).2)
      (vop (bvU lam v) ((hch lam : ℤ) - sθ lam θ - ((colL (hch lam) (sθ lam θ)).getD ℓ (0, [])).1)
        (bvU lam y)))
  else 0

/-- `c^row_θ = ⌈log₂ |rowL|⌉`. -/
noncomputable def crU (lam θ : ℕ) : ℕ := Nat.clog 2 (rowL (hch lam) (sθ lam θ)).length

/-- `c^col_θ = ⌈log₂ |colL|⌉`. -/
noncomputable def ccU (lam θ : ℕ) : ℕ := Nat.clog 2 (colL (hch lam) (sθ lam θ)).length

/-! ### `PiecesData` from functions indexed by `θ : ℕ` -/

/-- The fields of `PiecesData c₀ DP lam` for `N` pieces indexed by `θ < N`. -/
structure PiecesProps (c₀ DP lam N : ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (cr cc : ℕ → ℕ)
    (fr hr fc hc : ℕ → ℕ → ℕ → ℕ → ℤ) : Prop where
  one_le_n : 1 ≤ N
  n_le : N ≤ (2 * lam) ^ c₀
  sum_eq : ∀ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam → v < 2 ^ lam →
    ∑ θ ∈ Finset.range N, A θ x y u v = if x = v ∧ y = u then 1 else 0
  c_le : ∀ θ < N, ((cr θ + cc θ : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * lam + DP * phi lam
  row_eq : ∀ θ < N, ∀ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam → v < 2 ^ lam →
    A θ x y u v = ∑ ℓ ∈ Finset.range (2 ^ cr θ), fr θ x y ℓ * hr θ u v ℓ
  col_eq : ∀ θ < N, ∀ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam → v < 2 ^ lam →
    A θ x y u v = ∑ ℓ ∈ Finset.range (2 ^ cc θ), fc θ x u ℓ * hc θ y v ℓ
  A_bd : ∀ θ < N, ∀ x y u v, |A θ x y u v| ≤ 2 ^ (2 ^ (c₀ * lam))
  fr_bd : ∀ θ < N, ∀ a b ℓ, |fr θ a b ℓ| ≤ 2 ^ (2 ^ (c₀ * lam))
  hr_bd : ∀ θ < N, ∀ a b ℓ, |hr θ a b ℓ| ≤ 2 ^ (2 ^ (c₀ * lam))
  fc_bd : ∀ θ < N, ∀ a b ℓ, |fc θ a b ℓ| ≤ 2 ^ (2 ^ (c₀ * lam))
  hc_bd : ∀ θ < N, ∀ a b ℓ, |hc θ a b ℓ| ≤ 2 ^ (2 ^ (c₀ * lam))

/-- The `PiecesData` of functions with `PiecesProps`. -/
def mkPD {c₀ DP lam N : ℕ} {A : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ} {cr cc : ℕ → ℕ}
    {fr hr fc hc : ℕ → ℕ → ℕ → ℕ → ℤ} (h : PiecesProps c₀ DP lam N A cr cc fr hr fc hc) :
    PiecesData c₀ DP lam where
  n := N
  one_le_n := h.one_le_n
  n_le := h.n_le
  A θ := A θ.val
  cr θ := cr θ.val
  cc θ := cc θ.val
  fr θ := fr θ.val
  hr θ := hr θ.val
  fc θ := fc θ.val
  hc θ := hc θ.val
  sum_eq x y u v hx hy hu hv := by
    rw [Fin.sum_univ_eq_sum_range (fun θ => A θ x y u v)]
    exact h.sum_eq x y u v hx hy hu hv
  c_le θ := h.c_le θ.val θ.2
  row_eq θ := h.row_eq θ.val θ.2
  col_eq θ := h.col_eq θ.val θ.2
  A_bd θ := h.A_bd θ.val θ.2
  fr_bd θ := h.fr_bd θ.val θ.2
  hr_bd θ := h.hr_bd θ.val θ.2
  fc_bd θ := h.fc_bd θ.val θ.2
  hc_bd θ := h.hc_bd θ.val θ.2

/-! ### Computed tables -/

/-- A table of the pieces at one `λ`: `N = 4h+1` pieces; per piece `θ` the bits `cr θ`, `cc θ`
and the flat value lists `A θ` (index `((x·2^λ + y)·2^λ + u)·2^λ + v`), `fr θ`, `hr θ` (index
`(a·2^λ + b)·2^{cr θ} + ℓ`), `fc θ`, `hc θ` (index `(a·2^λ + b)·2^{cc θ} + ℓ`). -/
structure PTab where
  lam : ℕ
  N : ℕ
  cr : List ℕ
  cc : List ℕ
  A : List (List ℤ)
  fr : List (List ℤ)
  hr : List (List ℤ)
  fc : List (List ℤ)
  hc : List (List ℤ)
  deriving DecidableEq, Inhabited, Repr

namespace PTab

variable (t : PTab)

/-- `c^row_θ`. -/
def crf (θ : ℕ) : ℕ := t.cr.getD θ 0

/-- `c^col_θ`. -/
def ccf (θ : ℕ) : ℕ := t.cc.getD θ 0

/-- `A_θ(x,y,u,v)` (`0` off the box). -/
def Af (θ x y u v : ℕ) : ℤ :=
  if x < 2 ^ t.lam ∧ y < 2 ^ t.lam ∧ u < 2 ^ t.lam ∧ v < 2 ^ t.lam then
    (t.A.getD θ []).getD (((x * 2 ^ t.lam + y) * 2 ^ t.lam + u) * 2 ^ t.lam + v) 0
  else 0

/-- A factor read from the list `l θ` with `2^c` labels (`0` off the box). -/
def facf (l : List (List ℤ)) (c : ℕ → ℕ) (θ a b ℓ : ℕ) : ℤ :=
  if a < 2 ^ t.lam ∧ b < 2 ^ t.lam ∧ ℓ < 2 ^ c θ then
    (l.getD θ []).getD ((a * 2 ^ t.lam + b) * 2 ^ c θ + ℓ) 0
  else 0

/-- The row factors. -/
def frf (θ a b ℓ : ℕ) : ℤ := t.facf t.fr t.crf θ a b ℓ

/-- The row factors (right). -/
def hrf (θ a b ℓ : ℕ) : ℤ := t.facf t.hr t.crf θ a b ℓ

/-- The column factors. -/
def fcf (θ a b ℓ : ℕ) : ℤ := t.facf t.fc t.ccf θ a b ℓ

/-- The column factors (right). -/
def hcf (θ a b ℓ : ℕ) : ℤ := t.facf t.hc t.ccf θ a b ℓ

/-- The table holds the values of the `U` pieces at `t.lam`, at all arguments. -/
def EqU : Prop :=
  t.N = 4 * hch t.lam + 1 ∧ ∀ θ < t.N,
    t.crf θ = crU t.lam θ ∧ t.ccf θ = ccU t.lam θ ∧
    (∀ x y u v, t.Af θ x y u v = ApcU t.lam θ x y u v) ∧
    (∀ a b ℓ, t.frf θ a b ℓ = frU t.lam θ a b ℓ) ∧ (∀ a b ℓ, t.hrf θ a b ℓ = hrU t.lam θ a b ℓ) ∧
    (∀ a b ℓ, t.fcf θ a b ℓ = fcU t.lam θ a b ℓ) ∧ (∀ a b ℓ, t.hcf θ a b ℓ = hcU t.lam θ a b ℓ)

end PTab

end RingCSP.Unif
