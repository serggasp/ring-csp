module

public import RingCSP.Unif.UNodeDefs
public import RingCSP.Rcsp.SqrtDefs

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

/-! ### Segments -/

/-- `λ₀,i = 2^{2x₀+i}`, the segment length of level `i`. -/
def lam0 (x0 i : ℕ) : ℕ := 2 ^ (2 * x0 + i)

/-- The segment length `μ = max 1 (min λ λ₀)`. -/
def segLen (lam l0 : ℕ) : ℕ := max 1 (min lam l0)

/-- The number of segments `max 1 ⌈λ/μ⌉`. -/
def nSeg (lam mu : ℕ) : ℕ := max 1 ((lam + mu - 1) / mu)

/-- The width of segment `t`: `μ`, except `λ - (s-1)μ` for the last one (and beyond). -/
def segW (lam mu t : ℕ) : ℕ := if t + 1 < nSeg lam mu then mu else lam - (nSeg lam mu - 1) * mu

/-- The bits `[tμ, tμ + w_t)` of `a` (`0` for `t ≥ s`). -/
def segBits (lam mu a t : ℕ) : ℕ :=
  if t < nSeg lam mu then a / 2 ^ (t * mu) % 2 ^ segW lam mu t else 0

/-- The bits `[off, off + c)` of a label `ℓ`. -/
def bitsAt (ℓ off c : ℕ) : ℕ := ℓ / 2 ^ off % 2 ^ c

/-! ### Guarded table readers (zero pieces beyond `N`) -/

/-- `A_θ` of the table, `0` for `θ ≥ N`. -/
def gA (t : PTab) (θ x y u v : ℕ) : ℤ := if θ < t.N then t.Af θ x y u v else 0

/-- `c^row_θ`, `0` for `θ ≥ N`. -/
def gCr (t : PTab) (θ : ℕ) : ℕ := if θ < t.N then t.crf θ else 0

/-- `c^col_θ`, `0` for `θ ≥ N`. -/
def gCc (t : PTab) (θ : ℕ) : ℕ := if θ < t.N then t.ccf θ else 0

/-- `fr_θ`, `0` for `θ ≥ N`. -/
def gFr (t : PTab) (θ a b ℓ : ℕ) : ℤ := if θ < t.N then t.frf θ a b ℓ else 0

/-- `hr_θ`, `0` for `θ ≥ N`. -/
def gHr (t : PTab) (θ a b ℓ : ℕ) : ℤ := if θ < t.N then t.hrf θ a b ℓ else 0

/-- `fc_θ`, `0` for `θ ≥ N`. -/
def gFc (t : PTab) (θ a b ℓ : ℕ) : ℤ := if θ < t.N then t.fcf θ a b ℓ else 0

/-- `hc_θ`, `0` for `θ ≥ N`. -/
def gHc (t : PTab) (θ a b ℓ : ℕ) : ℤ := if θ < t.N then t.hcf θ a b ℓ else 0

/-! ### Segment tables -/

/-- The tables of one amplification: frame width `λ`, segment length `μ`, the pieces table at `μ`
(`tM`) and at the width of the last segment (`tL`). -/
structure STab where
  lam : ℕ
  mu : ℕ
  tM : PTab
  tL : PTab
  deriving DecidableEq, Inhabited, Repr

namespace STab

variable (st : STab)

/-- The number of segments. -/
def ns : ℕ := nSeg st.lam st.mu

/-- The width of segment `t`. -/
def w (t : ℕ) : ℕ := segW st.lam st.mu t

/-- The table of segment `t`. -/
def tabAt (t : ℕ) : PTab := if t + 1 < st.ns then st.tM else st.tL

/-- The base of the composite digits: `max tM.N tL.N`. -/
def NB : ℕ := max st.tM.N st.tL.N

/-- The number of composite pieces `NB^s`. -/
def NC : ℕ := st.NB ^ st.ns

/-- The piece of segment `t` in the composite piece `θ`. -/
def dig (θ t : ℕ) : ℕ := groupMap st.ns st.NB θ t

/-- Segment `t` of the argument `a`. -/
def sb (a t : ℕ) : ℕ := segBits st.lam st.mu a t

/-- The label offset of segment `t` (bits per segment read by `cf`). -/
def offC (cf : PTab → ℕ → ℕ) (θ t : ℕ) : ℕ :=
  ((List.range t).map fun t' => cf (st.tabAt t') (st.dig θ t')).sum

/-- The label of segment `t` read from the composite label `ℓ`. -/
def labAt (cf : PTab → ℕ → ℕ) (θ ℓ t : ℕ) : ℕ :=
  bitsAt ℓ (st.offC cf θ t) (cf (st.tabAt t) (st.dig θ t))

/-- `c^row` of the composite piece. -/
def crC (θ : ℕ) : ℕ := st.offC gCr θ st.ns

/-- `c^col` of the composite piece. -/
def ccC (θ : ℕ) : ℕ := st.offC gCc θ st.ns

/-- The composite piece `∏_t A_{θ_t}` on the segments. -/
def AC (θ x y u v : ℕ) : ℤ :=
  ((List.range st.ns).map fun t =>
    gA (st.tabAt t) (st.dig θ t) (st.sb x t) (st.sb y t) (st.sb u t) (st.sb v t)).prod

/-- A composite factor: the product of the factors `rd` of the segments, labels split by `cf`. -/
def facC (rd : PTab → ℕ → ℕ → ℕ → ℕ → ℤ) (cf : PTab → ℕ → ℕ) (θ a b ℓ : ℕ) : ℤ :=
  ((List.range st.ns).map fun t =>
    rd (st.tabAt t) (st.dig θ t) (st.sb a t) (st.sb b t) (st.labAt cf θ ℓ t)).prod

/-- Row factors (left). -/
def FrC (θ a b ℓ : ℕ) : ℤ := st.facC gFr gCr θ a b ℓ

/-- Row factors (right). -/
def HrC (θ a b ℓ : ℕ) : ℤ := st.facC gHr gCr θ a b ℓ

/-- Column factors (left). -/
def FcC (θ a b ℓ : ℕ) : ℤ := st.facC gFc gCc θ a b ℓ

/-- Column factors (right). -/
def HcC (θ a b ℓ : ℕ) : ℤ := st.facC gHc gCc θ a b ℓ

end STab

/-! ### The paper form of the rank bound -/

/-- The rank bound of `lem:pieces` in the paper's form (`it:pieces-rank`):
`cr θ + cc θ ≤ 2√2 λ + c₀ log₂(2λ)` for every `θ < N`. Its lower-order term is `≤ c₀ φ(λ)`, so it
implies the `c_le` field of `PiecesProps` with `DP = c₀`; the tables satisfy it. -/
def RankP (c₀ lam N : ℕ) (cr cc : ℕ → ℕ) : Prop :=
  ∀ θ < N, ((cr θ + cc θ : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * lam + c₀ * Real.logb 2 (2 * (lam : ℝ))

/-! ### Real parameters -/

/-- The term `q_i` at segment bound `λ₀`: `c₀ log₂(2λ₀)/(2λ₀)`. It is both the additive count term
(the `(2μ)^{c₀ s |Q|}` piece choices) and the multiplicative width term (the excess
`2λ c₀ log₂(2λ₀)/λ₀` of the label widths of a segment product). -/
noncomputable def qCl (c₀ l0 : ℕ) : ℝ := c₀ * Real.logb 2 (2 * (l0 : ℝ)) / (2 * (l0 : ℝ))

/-- `q_i = qCl c₀ λ₀,i`. -/
noncomputable def qC (c₀ x0 i : ℕ) : ℝ := qCl c₀ (lam0 x0 i)

/-- `ě_0 = 1/2`, `ě_{i+1} = (1/√2 + 8ζ_i + q_i) ě_i + 4/K̂_i + q_i` (the paper's `ě_i`, with
the constants `8ζ_i`, `4/K̂_i` of the Lean `ê_i`). -/
noncomputable def ehatS (c₀ x0 : ℕ) : ℕ → ℝ
  | 0 => 1 / 2
  | i + 1 => (1 / Real.sqrt 2 + 8 * zeta i + qC c₀ x0 i) * ehatS c₀ x0 i +
      4 / (Khat x0 i : ℝ) + qC c₀ x0 i

/-- The width excess of a segment product: `c₀ log₂(2λ) + 2λ c₀ log₂(2λ₀)/λ₀` (one segment:
`c₀ log₂(2λ)`; `s ≤ 2λ/λ₀` segments of `≤ λ₀` bits: `s c₀ log₂(2λ₀)`). -/
noncomputable def ExW (c₀ lam l0 : ℕ) : ℝ :=
  c₀ * Real.logb 2 (2 * (lam : ℝ)) + 2 * lam * c₀ * Real.logb 2 (2 * (l0 : ℝ)) / l0

/-- The total line-pair width of one `ι`: Part A's `Wamp` with `ExW` for `D_P φ(λ)`. Equal to
`(g⁴/√2 + g³)λ + g⁴/4 · c₀ log₂(2λ) + qCl c₀ λ₀ · g⁴ λ`. -/
noncomputable def WampS (g lam l0 c₀ : ℕ) : ℝ :=
  ((g : ℝ) ^ 4 / Real.sqrt 2 + (g : ℝ) ^ 3) * lam + (g : ℝ) ^ 4 / 4 * ExW c₀ lam l0

/-- The first `x₀` of the segment variant: `max 24 (c₀ + 1)`. -/
def x1S (c₀ : ℕ) : ℕ := max 24 (c₀ + 1)

end RingCSP.UnifSeg
