module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

/-! ## Parameters -/

/-- `k' = max 2 (min k N)`. -/
def hsK (N k : ℕ) : ℕ := max 2 (min k N)

/-- `⌊log₂ s⌋ + 4`, an approximation of `log₂(4 e s)` within the factors `0.8` and `1.6`. -/
def hsLs (s : ℕ) : ℕ := Nat.log 2 s + 4

/-- `D = 40 k² s (⌊log₂ s⌋ + 4)`; the CS rule uses `p = 1/D`. -/
def hsD (k s : ℕ) : ℕ := 40 * k ^ 2 * s * hsLs s

/-- `p = 1/D`. -/
def hsPr (k s : ℕ) : ℚ := 1 / (hsD k s : ℚ)

/-- `Δ = 8 k s D^{k−1} = 2 k γ' s` with `γ' = 4 p^{1−k}`. -/
def hsDl (k s : ℕ) : ℕ := 8 * k * s * hsD k s ^ (k - 1)

/-! ## The list with the parameters `p`, `Δ` -/

section HS

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The elements of degree `> Δ` in `G_S` (phase-1 `hsHi` with `Δ` in place of `hsDelta k ε`). -/
noncomputable def hsHiP (k Δ : ℕ) (R₁ : QueryRule (VP V k)) (H : Hyp V) (S : Finset (VP V k)) :
    Finset V :=
  univ.filter fun v => Δ < deg (hsG k R₁ H S) v

open Classical in
/-- The pairs `(S, S'')` (phase-1 `hsPairs` with `p` and `Δ` as parameters). -/
noncomputable def hsPairsP (k : ℕ) (p : ℚ) (Δ : ℕ) (R₁ : QueryRule (VP V k)) (R₂ : QueryRule V)
    (H : Hyp V) : Finset (Finset (VP V k) × Finset V) :=
  ((univ : Finset (Finset (VP V k))).filter fun S =>
      (S.card : ℝ) ≤ 8 * (k : ℝ) ^ 2 * (p : ℝ) * Fintype.card (VP V k) ∧
        (hsRun1 k R₁ H S).1 = S ∧ ∅ ∉ hsG k R₁ H S).biUnion fun S =>
    ((hsHiP k Δ R₁ H S).powerset.filter fun S'' =>
        (hsRun2 k R₁ R₂ H S S'').1 = S'' ∧ ∅ ∉ hsOutH k R₁ R₂ H S S'').image fun S'' => (S, S'')

/-- The entry `((S \ D) ∪ S'', H'')` of the pair `(S, S'')`. -/
noncomputable def hsEntry (k : ℕ) (R₁ : QueryRule (VP V k)) (R₂ : QueryRule V) (H : Hyp V)
    (x : Finset (VP V k) × Finset V) : Finset V × Hyp V :=
  (x.1.toLeft ∪ x.2, hsOutH k R₁ R₂ H x.1 x.2)

/-- A list of pairs enumerates `hsPairsP` without repetition. -/
def HsEnum (k : ℕ) (p : ℚ) (Δ : ℕ) (R₁ : QueryRule (VP V k)) (R₂ : QueryRule V) (H : Hyp V)
    (pl : List (Finset (VP V k) × Finset V)) : Prop :=
  pl.Nodup ∧ ∀ x, x ∈ pl ↔ x ∈ hsPairsP k p Δ R₁ R₂ H

end HS

end RingCSP.Sparse3
