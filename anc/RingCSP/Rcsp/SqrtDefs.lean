module

public import RingCSP.Rcsp.GenDefs
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

@[expose] public section

namespace RingCSP.Rcsp

open RingCSPSpec

/-- `φ(λ) = √λ · log₂(λ+2)`. -/
noncomputable def phi (lam : ℝ) : ℝ := Real.sqrt lam * Real.logb 2 (lam + 2)

/-- Achievability with the extra factor `2^{D φ(λ)}` (`PLAN-sqrt.md` §1.1). -/
def AchievableS (K : ℕ) (e D : ℝ) : Prop :=
  ∀ lam : ℕ, 1 ≤ lam → ∀ d : Sym2 (Fin K) → ℕ, (∀ E, ¬ E.IsDiag → 1 ≤ d E ∧ d E ≤ 2 ^ lam) →
    OCost (ZNF K d) ⌊(2 : ℝ) ^ (e * (K : ℝ) ^ 2 * lam + D * phi lam)⌋₊

/-- The data of `lem:pieces` at one `λ` (`PLAN-sqrt.md` §1.2): `n` integer pieces `A θ` summing to
`T = [x = v][y = u]` on `[0, 2^λ)^4`, each factoring through `2^{cr θ}` terms across the row cut and
`2^{cc θ}` terms across the column cut, with `cr θ + cc θ ≤ 2√2 λ + D_P φ(λ)`, and all values (on
all arguments) at most `2^(2^(c₀ λ))` in absolute value. -/
structure PiecesData (c₀ DP lam : ℕ) where
  n : ℕ
  one_le_n : 1 ≤ n
  n_le : n ≤ (2 * lam) ^ c₀
  A : Fin n → ℕ → ℕ → ℕ → ℕ → ℤ
  cr : Fin n → ℕ
  cc : Fin n → ℕ
  fr : Fin n → ℕ → ℕ → ℕ → ℤ
  hr : Fin n → ℕ → ℕ → ℕ → ℤ
  fc : Fin n → ℕ → ℕ → ℕ → ℤ
  hc : Fin n → ℕ → ℕ → ℕ → ℤ
  sum_eq : ∀ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam → v < 2 ^ lam →
    ∑ θ, A θ x y u v = if x = v ∧ y = u then 1 else 0
  c_le : ∀ θ, ((cr θ + cc θ : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * lam + DP * phi lam
  row_eq : ∀ θ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam → v < 2 ^ lam →
    A θ x y u v = ∑ ℓ ∈ Finset.range (2 ^ cr θ), fr θ x y ℓ * hr θ u v ℓ
  col_eq : ∀ θ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam → v < 2 ^ lam →
    A θ x y u v = ∑ ℓ ∈ Finset.range (2 ^ cc θ), fc θ x u ℓ * hc θ y v ℓ
  A_bd : ∀ θ x y u v, |A θ x y u v| ≤ 2 ^ (2 ^ (c₀ * lam))
  fr_bd : ∀ θ a b ℓ, |fr θ a b ℓ| ≤ 2 ^ (2 ^ (c₀ * lam))
  hr_bd : ∀ θ a b ℓ, |hr θ a b ℓ| ≤ 2 ^ (2 ^ (c₀ * lam))
  fc_bd : ∀ θ a b ℓ, |fc θ a b ℓ| ≤ 2 ^ (2 ^ (c₀ * lam))
  hc_bd : ∀ θ a b ℓ, |hc θ a b ℓ| ≤ 2 ^ (2 ^ (c₀ * lam))

/-- Paper `lem:pieces`, adapted (`PLAN-sqrt.md` §1.2). -/
def PiecesSpec (c₀ DP : ℕ) : Prop := ∀ lam : ℕ, 1 ≤ lam → Nonempty (PiecesData c₀ DP lam)

/-! ### Cost expressions of one level (`PLAN-sqrt.md` §1.3) -/

/-- The cost bound given by `AchievableS K e D` at `λ'` for a merged instance whose functions
cost `tM`. -/
noncomputable def costS (K : ℕ) (e D : ℝ) (lam' tM : ℕ) : ℕ :=
  ⌊(2 : ℝ) ^ (e * (K : ℝ) ^ 2 * lam' + D * phi lam')⌋₊ * (tM + 2) + 2

/-- The width bound `λ'` after the Chernoff grouping. -/
noncomputable def lamC (W P : ℝ) (g K : ℕ) (ζ : ℝ) : ℕ :=
  max 1 ⌈(W + 3 * ζ * g * P) / (K : ℝ) ^ 2⌉₊

/-- The cost of a class function after the Chernoff grouping (functions of cost `t`). -/
noncomputable def tC (W P : ℝ) (g K : ℕ) (ζ : ℝ) (t : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ ((W + 3 * ζ * g * P) / (K : ℝ) ^ 2)⌉₊ * (g * (t + 1) + 2) + 1

/-- The cost of a line function of the expanded instance (pieces values of `2^{c₀λ}` bits). -/
def lineT (g lam c₀ : ℕ) : ℕ :=
  2 ^ (g ^ 3 * lam) * ((g + g ^ 3) * (3 * 2 ^ (c₀ * lam) + 8) + 2) + 1

/-- The total line-pair width `W` of one `ι`. -/
noncomputable def Wamp (g lam DP : ℕ) : ℝ :=
  ((g : ℝ) ^ 4 / Real.sqrt 2 + (g : ℝ) ^ 3) * lam + (g : ℝ) ^ 4 / 4 * DP * phi lam

/-- The row-sum bound `P = 2 g³ λ` (so that line-pair widths are at most `P/g = 2g²λ`). -/
noncomputable def Pamp (g lam : ℕ) : ℝ := 2 * (g : ℝ) ^ 3 * lam

/-! ### Parameters (`PLAN-sqrt.md` §1.5) -/

/-- `k_0 = x₀`, `k_{j+1} = 2 k_j + 6j + 2x₀` (`K̂_j = 2^{k_j}`). -/
def kk (x0 : ℕ) : ℕ → ℕ
  | 0 => x0
  | j + 1 => 2 * kk x0 j + 6 * j + 2 * x0

/-- `K̂_0 = 2^{x₀}`, `K̂_{j+1} = ĝ_j²`. -/
def Khat (x0 : ℕ) : ℕ → ℕ
  | 0 => 2 ^ x0
  | j + 1 => (2 ^ (3 * j + x0) * Khat x0 j) ^ 2

/-- `ĝ_j = 2^{3j+x₀} K̂_j`. -/
def ghat (x0 j : ℕ) : ℕ := 2 ^ (3 * j + x0) * Khat x0 j

/-- `ζ_j = 2^{-j-5}`. -/
noncomputable def zeta (j : ℕ) : ℝ := 1 / (2 : ℝ) ^ (j + 5)

/-- `ê_0 = 1/2`, `ê_{j+1} = (1/√2 + 8ζ_j) ê_j + 4/K̂_j`. -/
noncomputable def ehat (x0 : ℕ) : ℕ → ℝ
  | 0 => 1 / 2
  | j + 1 => (1 / Real.sqrt 2 + 8 * zeta j) * ehat x0 j + 4 / (Khat x0 j : ℝ)

/-- `D̂_0 = 3`, `D̂_{j+1} = C ĝ_j⁴ (D̂_j + 1)`. -/
noncomputable def Dhat (x0 : ℕ) (C : ℝ) : ℕ → ℝ
  | 0 => 3
  | j + 1 => C * (ghat x0 j : ℝ) ^ 4 * (Dhat x0 C j + 1)

/-! ### General instances (`PLAN-sqrt.md` §2) -/

/-- The cost of `lem:general` with an `AchievableS K e D` algorithm. -/
noncomputable def generalCostG (K : ℕ) (e D : ℝ) (L B : ℝ) (m : ℕ) : ℕ :=
  ⌊(2 : ℝ) ^ (e * (K : ℝ) ^ 2 * gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) +
      D * phi (gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6)))⌋₊ *
    (gT (gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6)) (K ^ 6) (t2 L B (K ^ 6) m) + 2) + 2

/-- The number of partitions `p(n)`. -/
def pcount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

end RingCSP.Rcsp

namespace RingCSP.Rcsp.Grid

/-! ### The decomposition of one choice of pieces `ι` (`PLAN-sqrt.md` §1.3, step 4) -/

variable {c₀ DP lam g : ℕ} (d : Sym2 (Cell g) → ℕ) (pd : PiecesData c₀ DP lam)
  (ι : Rect g → Fin pd.n)

/-- Merge rows (`true`) iff `∑_q cr(ι q) ≤ ∑_q cc(ι q)`. -/
def oS : Bool := decide (∑ q, pd.cr (ι q) ≤ ∑ q, pd.cc (ι q))

/-- The number of bits of the factorization of `q` along `oS`. -/
def cS (q : Rect g) : ℕ := if oS pd ι then pd.cr (ι q) else pd.cc (ι q)

/-- The rank used for `q`: `2^{cS}` if `cS ≤ 2λ`, else the trivial factorization through
`d1 · d2` terms. -/
def rS (q : Rect g) : ℕ := if cS pd ι q ≤ 2 * lam then 2 ^ cS pd ι q else d1 d q * d2 d q

/-- Left functions of the decomposition along `oS`. -/
def LfS (q : Rect g) (a b ℓ : ℕ) : ℤ :=
  if cS pd ι q ≤ 2 * lam then
    (if oS pd ι then pd.fr (ι q) a b ℓ else pd.fc (ι q) a b ℓ)
  else (if ℓ = a * d2 d q + b then 1 else 0)

/-- Right functions of the decomposition along `oS`. -/
def RfS (q : Rect g) (a b ℓ : ℕ) : ℤ :=
  if cS pd ι q ≤ 2 * lam then
    (if oS pd ι then pd.hr (ι q) a b ℓ else pd.hc (ι q) a b ℓ)
  else if ℓ < d1 d q * d2 d q then
    (if oS pd ι then pd.A (ι q) (ℓ / d2 d q) (ℓ % d2 d q) a b
     else pd.A (ι q) (ℓ / d2 d q) a (ℓ % d2 d q) b)
  else 0

end RingCSP.Rcsp.Grid
