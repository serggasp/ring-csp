module

public import RingCSP.Rcsp.GridDefs
public import RingCSP.Rcsp.CrossDefs

/-!
# Definitions for the amplification step: pieces, orientation, decompositions, costs

* `Prow lam`, `Pcol lam`: the pieces `T_row`, `T_col` of `lem:crossing` on copies with values
  `< 2^λ`, read through their binary digits.
* `pieceOf lam σ`: the piece of each rectangle chosen by `σ` (`true` = `T_row`).
* `orient σ`: merge rows (`true`) if at least half of the rectangles carry `T_row`, else columns.
* `rnk`, `Lfun`, `Rfun`: the decomposition of each piece across the cut `orient σ`: by
  `lem:crossing` if the piece matches the cut, and the trivial decomposition (labels are the
  values of the left pair) otherwise.
* `gLam`, `gT`: the bound `λ'` and the cost of a class function after grouping.
* `rho`, `ampTerm`: the constant `ρ` of `eq:rho` and the cost bound for one map `σ`.
-/

@[expose] public section

namespace RingCSP.Rcsp

/-- The constant `ρ = 1/2 + log₂ 12 / 8` of `eq:rho`. -/
noncomputable def rho : ℝ := 1 / 2 + Real.logb 2 12 / 8

/-- The width bound `λ' = max(1, ⌈W/K² + 2P√g⌉)` after grouping (`lem:grouping`). -/
noncomputable def gLam (K : ℕ) (W P : ℝ) (g : ℕ) : ℕ :=
  max 1 ⌈W / (K : ℝ) ^ 2 + 2 * P * Real.sqrt g⌉₊

/-- The cost of a class function after grouping: at most `2^{λ'/2}` assignments of internal
variables, each a product of at most `g` functions of cost `tM`. -/
noncomputable def gT (lam' g tM : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ ((lam' : ℝ) / 2)⌉₊ * (g * (tM + 1) + 2) + 1

namespace Grid

open _root_.RingCSP.Rcsp.Cross

variable {g : ℕ}

/-- The piece `T_row` on copies with values `x, y, u, v`, through their binary digits. -/
def Prow (lam : ℕ) : Pieces g := fun _ x y u v =>
  Trow (bitsOf lam x) (bitsOf lam y) (bitsOf lam u) (bitsOf lam v)

/-- The piece `T_col` on copies with values `x, y, u, v`, through their binary digits. -/
def Pcol (lam : ℕ) : Pieces g := fun _ x y u v =>
  Tcol (bitsOf lam x) (bitsOf lam y) (bitsOf lam u) (bitsOf lam v)

/-- The piece chosen by `σ`: `T_row` where `σ q = true`, `T_col` elsewhere. -/
def pieceOf (lam : ℕ) (σ : Rect g → Bool) : Pieces g := fun q =>
  if σ q then Prow lam q else Pcol lam q

/-- Merge rows (`true`) if at least half of the rectangles carry `T_row`, else columns. -/
def orient (σ : Rect g → Bool) : Bool :=
  decide (Fintype.card (Rect g) ≤ 2 * (Finset.univ.filter fun q => σ q = true).card)

variable (d : Sym2 (Cell g) → ℕ)

/-- The rank of the decomposition of the piece of `q` across the cut `orient σ`. -/
def rnk (lam : ℕ) (σ : Rect g → Bool) (q : Rect g) : ℕ :=
  if σ q = orient σ then (if orient σ then (Lrow lam).card else (Lcol lam).card)
  else d1 d q * d2 d q

/-- The left functions: `τ_ω` (`τ'_ω`) of `lem:crossing`, or for the trivial decomposition the
indicator that the label `ℓ` encodes the values `(a, b)` of the left pair. -/
noncomputable def Lfun (lam : ℕ) (σ : Rect g → Bool) : Rect g → ℕ → ℕ → ℕ → ℤ := fun q a b ℓ =>
  if σ q = orient σ then
    (if orient σ then tauRow ((Lrow lam).toList.getD ℓ default) (bitsOf lam a) (bitsOf lam b)
     else tauCol ((Lcol lam).toList.getD ℓ default) (bitsOf lam a) (bitsOf lam b))
  else (if ℓ = a * d2 d q + b then 1 else 0)

/-- The right functions: `β_ω` (`β'_ω`) of `lem:crossing`, or for the trivial decomposition
the piece evaluated at the left pair encoded by `ℓ` and the right pair `(a, b)`. -/
noncomputable def Rfun (lam : ℕ) (σ : Rect g → Bool) : Rect g → ℕ → ℕ → ℕ → ℤ := fun q a b ℓ =>
  if σ q = orient σ then
    (if orient σ then betaRow ((Lrow lam).toList.getD ℓ default) (bitsOf lam a) (bitsOf lam b)
     else betaCol ((Lcol lam).toList.getD ℓ default) (bitsOf lam a) (bitsOf lam b))
  else
    (if orient σ then Pcol lam q (ℓ / d2 d q) (ℓ % d2 d q) a b
     else Prow lam q (ℓ / d2 d q) a (ℓ % d2 d q) b)

/-- Cost of a line function (a row or a column of the expanded instance), see
`lem:amplify`, Step 2. -/
def tRow (g lam : ℕ) : ℕ := 2 ^ (g ^ 3 * lam) * ((g + g ^ 3) * (3 * lam + 8) + 2) + 1

/-- The cost bound for one map `σ`, with the algorithm for `K` constraints (exponent `e`,
constant `κ`) applied after grouping the `g` lines into `K` classes. -/
noncomputable def ampTerm (K g lam : ℕ) (e κ : ℝ) : ℕ :=
  ⌊κ * (2 : ℝ) ^ (e * (K : ℝ) ^ 2 *
      gLam K ((rho * (g : ℝ) ^ 4 + (g : ℝ) ^ 3) * lam) ((g : ℝ) ^ 3 * lam) g)⌋₊ *
    (gT (gLam K ((rho * (g : ℝ) ^ 4 + (g : ℝ) ^ 3) * lam) ((g : ℝ) ^ 3 * lam) g) g
      (tRow g lam) + 2) + 2

end Grid

end RingCSP.Rcsp
