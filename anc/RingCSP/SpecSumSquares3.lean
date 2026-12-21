/-
Ring CSP paper, Lean specification addendum for `thm:sum-squares` with the sharpened exponent
(statements only, no proofs). Labels as in the revised paper. It mirrors
`RingCSPSpecSumSquares2.lean`, whose exponent `2 + 2√2` is lowered to `1 + 2√2` here.

Statements.

* `thm:sum-squares`, part `it:sos-poly`, with the sharpened exponent. For every integer `λ ≥ 1`
  and `N = 2^λ` there are `r` and integer matrices `F_i, F'_i` (`i < r`) with
  `(Σ_x X_x²)(Σ_y Y_y²) = Σ_{i<r} f_i f'_i` in `ℤ[X, Y]` (`SosIdentity`: bilinear forms with
  integer coefficients, no scalar factor) and `r = O(N^{√2}(log₂ N + 2)^{1+2√2})`.
  `ThmSumSquaresPolylog3`: the `O` with an absolute constant `C > 0`.
* The extension of `it:sos-poly` to every integer `N ≥ 1` (the paragraph after
  `thm:sum-squares`). `ThmSumSquaresAllN3`: an absolute `C > 0` such that for every `N ≥ 1` there
  are `r` and integer `N × N` matrices `F_i, F'_i` with `(Σ_{x<N} X_x²)(Σ_{y<N} Y_y²) =
  Σ_{i<r} f_i f'_i` in `ℤ[X, Y]` and `r ≤ C · N^{√2} · (log₂ N + 2)^{1+2√2}`.

The identity over every commutative ring and the count `2r` of squares over `ℂ` of
`thm:sum-squares` are not restated: `RingCSPSpecA3.SosAllRings` and `RingCSPSpecA3.SosComplex` hold for every
`SosIdentity`, for every `N`, so they apply to the identities here unchanged.

Deviations from the paper.

1. `log N` is `log₂ N`, and `O(·)` is an existential constant `C > 0` quantified before `λ`
   (resp. `N`), as in `RingCSPSpecA3` and `RingCSPSpecSumSquares2`. For `N = 2^λ`, `log₂ N + 2 = λ + 2` is
   written `(λ : ℝ) + 2`.
2. No explicit-constant form is stated (unlike `RingCSPSpecSumSquares2.ThmSumSquaresPolylog2Explicit`):
   the proof gives one (`RingCSP.SumSq3.thm_sum_squares_polylog3_explicit`, constant
   `polyC3 = 4√2 · 10⁹ · e^{c/√2 + 3·10⁵√2} · K^{1/2+√2}`, `K = polyK 1 300000`), but that
   constant is new, so it is kept out of the specification.
3. The count `M` of the paper is the `r` of `SosIdentity`; the statement asserts existence of an
   identity with at most this many products, as `RingCSPSpecA3.ThmSumSquares` does. The hypothesis
   `h ≥ 2` least with `p(h) ≥ 2^λ` of the paper's statement only fixes the construction, so it is
   not part of the statement. The items `it:sos-exact` (in `RingCSPSpecA3.ThmSumSquares`) and
   `it:sos-poly` (here) are stated for separate identities; nothing is lost, since of two
   identities the one with fewer products meets both bounds.
4. `ThmSumSquaresAllN3`: the paper's proof sets all but `N` of the indeterminates to `0` in the
   identity for `λ = max{1, ⌈log₂ N⌉}`; the statement is the resulting identity in the `2N`
   indeterminates `X_x, Y_y` (`x, y < N`), with the bound in the paper's form; the factor
   `2^{√2}(3/2)^{1+2√2}` from `N ≤ 2^λ ≤ 2N` is absorbed in `C`. `rem:sum-squares` is not
   restated: its constant is the `C` here (enlarged to `C ≥ 1`), its exponent is now `1 + 2√2`,
   and its bound on `σ_ℂ` is arithmetic from `RingCSPSpecA3.SosComplex`.
5. Not a deviation of statement, but of proof : the paper and
   Lean both bound the sum of the minima by `2(2h+1) Σ_{j ≤ 2h} p(j)`. The paper then uses
   `p(j) ≤ e^{c√j}` for `j < E/4` and `p(j) < e^{c√j}/j` (the upper bound of `eq:lehmer`) for
   `E/4 ≤ j ≤ E`, `E = 2h`. Lean does not prove the pointwise `1/E` bound; it proves directly
   `Σ_{j ≤ m} p(j) ≤ 2·10⁹ e^{c√m}/√(m+1)` from the recursion
   `m S(m) = Σ_{k=1}^{m} (σ(k)+1) S(m−k)` of the partial sums `S`, with the majorant
   `e^{c√m}/√(m+1) · (1 − 256/√(m + 2^18))`. Same exponent `1 + 2√2`. `lem:part-lower` is used
   with the constant `3·10⁵` in place of `5` (`PartLower 1 300000`); it only changes the constant.
-/
module

public import RingCSP.SpecA3

@[expose] public section

namespace RingCSPSpecSumSquares3

open RingCSPSpecA3

/-- `thm:sum-squares`(`it:sos-poly`), sharpened exponent: `r = O(N^{√2} (log₂ N + 2)^{1+2√2})` for
`N = 2^λ`, `λ ≥ 1`, with an absolute constant. -/
def ThmSumSquaresPolylog3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ lam : ℕ, 1 ≤ lam →
    ∃ (r : ℕ) (F F' : Fin r → Fin (2 ^ lam) → Fin (2 ^ lam) → ℤ),
      SosIdentity (2 ^ lam) r F F' ∧
      (r : ℝ) ≤ C * (2 : ℝ) ^ (Real.sqrt 2 * lam) * ((lam : ℝ) + 2) ^ (1 + 2 * Real.sqrt 2)

/-- The extension of `thm:sum-squares`(`it:sos-poly`) to every integer `N ≥ 1`, sharpened exponent:
`r ≤ C N^{√2} (log₂ N + 2)^{1+2√2}`. -/
def ThmSumSquaresAllN3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ (r : ℕ) (F F' : Fin r → Fin N → Fin N → ℤ),
      SosIdentity N r F F' ∧
      (r : ℝ) ≤ C * (N : ℝ) ^ Real.sqrt 2 * (Real.logb 2 N + 2) ^ (1 + 2 * Real.sqrt 2)

end RingCSPSpecSumSquares3
