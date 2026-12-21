/-
Ring CSP paper, Lean specification addendum for `thm:sum-squares` (statements only, no proofs).
Labels as in the revised paper.

Statements.

* `thm:sum-squares`, part `it:sos-poly`, with the revised exponent. For every integer `λ ≥ 1`
  and `N = 2^λ` there are `r` and integer matrices `F_i, F'_i` (`i < r`) with
  `(Σ_x X_x²)(Σ_y Y_y²) = Σ_{i<r} f_i f'_i` in `ℤ[X, Y]` (`SosIdentity`: bilinear forms with
  integer coefficients, no scalar factor) and `r = O(N^{√2}(log₂ N + 2)^{2+2√2})`.
  `ThmSumSquaresPolylog2`: the `O` with an absolute constant `C > 0` (the paper's form).
  `ThmSumSquaresPolylog2Explicit`: the same with the explicit constant `polyC 1 300000` of
  `RingCSP.A3.thm_sum_squares_hr_explicit` (which proves the exponent `4 + 2√2` with this
  constant); it implies `ThmSumSquaresPolylog2`.
* The extension of `it:sos-poly` to every integer `N ≥ 1` (the paragraph after
  `thm:sum-squares`). `ThmSumSquaresAllN`: an absolute `C > 0` such that for every `N ≥ 1` there
  are `r` and integer `N × N` matrices `F_i, F'_i` with `(Σ_{x<N} X_x²)(Σ_{y<N} Y_y²) =
  Σ_{i<r} f_i f'_i` in `ℤ[X, Y]` and `r ≤ C · N^{√2} · (log₂ N + 2)^{2+2√2}`.

The identity over every commutative ring and the count `2r` of squares over `ℂ` of
`thm:sum-squares` are not restated: `RingCSPSpecA3.SosAllRings` and `RingCSPSpecA3.SosComplex` hold for every
`SosIdentity`, for every `N`, so they apply to the identities here unchanged.

Deviations from the paper.

1. `log N` is `log₂ N`, and `O(·)` is an existential constant `C > 0` quantified before `λ`
   (resp. `N`), as in `RingCSPSpecA3`. For `N = 2^λ`, `log₂ N + 2 = λ + 2` is written `(λ : ℝ) + 2`.
2. The explicit form `ThmSumSquaresPolylog2Explicit` is not in the paper (which states only the
   `O`); it is added because the planned proof gives it at no extra cost and it is the exact
   counterpart of the existing Lean statement for the exponent `4 + 2√2` (same constant
   `polyC 1 300000 = 8 e^{c/√2 + 3·10^5·√2} K^{2+√2}`, only the exponent of `λ + 2` changes).
3. The count `M` of the paper is the `r` of `SosIdentity`; the statement asserts existence of an
   identity with at most this many products, as `RingCSPSpecA3.ThmSumSquares` does. The hypothesis
   `h ≥ 2` least with `p(h) ≥ 2^λ` of the paper's statement only fixes the construction, so it is
   not part of the statement. The items `it:sos-exact` (in `RingCSPSpecA3.ThmSumSquares`) and
   `it:sos-poly` (here) are stated for separate identities; nothing is lost, since of two
   identities the one with fewer products meets both bounds.
4. `ThmSumSquaresAllN`: the paper's proof sets all but `N` of the indeterminates to `0` in the
   identity for `λ = max{1, ⌈log₂ N⌉}`; the statement is the resulting identity in the `2N`
   indeterminates `X_x, Y_y` (`x, y < N`), with the bound in the paper's form; the factor
   `2^{√2}(3/2)^{2+2√2}` from `N ≤ 2^λ ≤ 2N` is absorbed in `C`. `rem:sum-squares` is not
   restated: its constant is the `C` here (enlarged to `C ≥ 1`), and its bound on `σ_ℂ` is
   arithmetic from `RingCSPSpecA3.SosComplex`.
5. Not a deviation of statement, but of proof : the paper sharpens
   the minimum of the two cuts with the factor `1/E` of `eq:lehmer` and a case split on `|θ|`;
   the Lean proof bounds instead the sum over `θ` of the minima by twice `Σ_{j ≤ 2h} p(j)` and
   uses the weaker upper bound `p(E) ≤ 1000 · e^{c√E}/√(E+1)`, proved from Euler's recursion. It
   gives the same exponent `2 + 2√2`. The explicit constant `polyC 1 300000` (that of
   `RingCSP.A3.thm_sum_squares_hr_explicit`) is not sharp: the route needs only `K^{1+√2}` where
   `polyC` carries `K^{2+√2}`.
-/
module

public import RingCSP.SpecA3

@[expose] public section

namespace RingCSPSpecSumSquares2

open RingCSPSpecA3

/-- `thm:sum-squares`(`it:sos-poly`), revised exponent: `r = O(N^{√2} (log₂ N + 2)^{2+2√2})` for
`N = 2^λ`, `λ ≥ 1`, with an absolute constant. -/
def ThmSumSquaresPolylog2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ lam : ℕ, 1 ≤ lam →
    ∃ (r : ℕ) (F F' : Fin r → Fin (2 ^ lam) → Fin (2 ^ lam) → ℤ),
      SosIdentity (2 ^ lam) r F F' ∧
      (r : ℝ) ≤ C * (2 : ℝ) ^ (Real.sqrt 2 * lam) * ((lam : ℝ) + 2) ^ (2 + 2 * Real.sqrt 2)

/-- `thm:sum-squares`(`it:sos-poly`), revised exponent, with the explicit constant
`polyC 1 300000` of the existing Lean statement for the exponent `4 + 2√2`. -/
def ThmSumSquaresPolylog2Explicit : Prop :=
  ∀ lam : ℕ, 1 ≤ lam →
    ∃ (r : ℕ) (F F' : Fin r → Fin (2 ^ lam) → Fin (2 ^ lam) → ℤ),
      SosIdentity (2 ^ lam) r F F' ∧
      (r : ℝ) ≤ polyC 1 300000 * (2 : ℝ) ^ (Real.sqrt 2 * lam) *
        ((lam : ℝ) + 2) ^ (2 + 2 * Real.sqrt 2)

/-- The extension of `thm:sum-squares`(`it:sos-poly`) to every integer `N ≥ 1`:
`r ≤ C N^{√2} (log₂ N + 2)^{2+2√2}`. -/
def ThmSumSquaresAllN : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ (r : ℕ) (F F' : Fin r → Fin N → Fin N → ℤ),
      SosIdentity N r F F' ∧
      (r : ℝ) ≤ C * (N : ℝ) ^ Real.sqrt 2 * (Real.logb 2 N + 2) ^ (2 + 2 * Real.sqrt 2)

end RingCSPSpecSumSquares2
