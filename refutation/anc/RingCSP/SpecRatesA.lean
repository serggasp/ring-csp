/-
Ring CSP paper, Lean specification: `cor:rates` on single-tape Turing machines (statement only, no
proof).

Paper `cor:rates`: the number of satisfying assignments of a `k`-CNF formula with `m` clauses
in time `2^{O(k m/√log(2+m))} · poly(n)`. Stated: there are absolute constants `c₀` (in the
exponent) and `d` (the degree of the polynomial in the input length) such that for every `k ≥ 2`
one machine counts within `c · ⌈2^{c₀ k m/√log₂(2+m)}⌉ · (|input| + 1)^d` steps, with `m` the
number of clauses as written (repetitions included; deliberately: the paper's `m` is that of a
formula without repeated clauses, and removing repetitions only lowers the bound) and `c`
depending on `k`. The degree `d` is chosen before `k` (the paper's `poly(n)` does not say whether
its degree depends on `k`); this is the stronger form. As in `cor:main`, the
polynomial is in the input length, which is at least `n`; for formulas with long variable names it
may exceed `poly(n)`.

Deviation from the paper (to be reported with the proof): the paper proves `cor:rates` with the
algorithm of `thm:rcsp-sqrt` over `ℤ/2^{n+1}`; the formal proof is planned through the bound in `m`
of the formal-math development (`CountedRoute.boundInMHolds`, ported under `External/`), whose
algorithm is that of the Anthropic preprints, not that of `thm:rcsp-sqrt`.
-/
module

public import RingCSP.Spec

@[expose] public section

namespace RingCSPSpecRatesA

open RingCSPSpec

/-- The time bound `c · ⌈2^{c₀ k m / √log₂(2 + m)}⌉ · (|input| + 1)^d`, `m` the number of clauses. -/
noncomputable def ratesABound (Γ : Type) [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    (c₀ : ℝ) (k c d : ℕ) (F : Formula) : ℕ :=
  c * ⌈(2 : ℝ) ^ (c₀ * k * F.length / Real.sqrt (Real.logb 2 (2 + F.length)))⌉₊ *
    (((Algolean.Problems.SAT.encodingOver (Γ := Γ)).encode F).length + 1) ^ d

/-- Paper `cor:rates`: `#k`-SAT in time `2^{O(k m/√log(2+m))}` times a polynomial in the input
length, with the constant in the exponent and the degree absolute. -/
def CorRatesA : Prop :=
  ∃ (c₀ : ℝ) (d : ℕ), 0 < c₀ ∧ ∀ k : ℕ, 2 ≤ k →
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (out : Bool → Γ) (c : ℕ),
      Function.Injective out ∧ CountsWithin M k out (ratesABound Γ c₀ k c d)

end RingCSPSpecRatesA
