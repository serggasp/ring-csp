module

public import Mathlib

@[expose] public section

namespace RingCSP.Cont

open Finset

/-- The weight of a set of indices. -/
def setWt (w : ℕ → ℕ) (S : Finset ℕ) : ℕ := ∑ i ∈ S, w i

/-- Tie-breaking weights `wt'_i = M wt_i + 2^m − 2^{m−1−i}` (`M ≥ m 2^m` in the applications). -/
def lexWt (M m : ℕ) (wt : ℕ → ℕ) (i : ℕ) : ℕ := M * wt i + 2 ^ m - 2 ^ (m - 1 - i)

/-- KKN's order on index sets of equal weight: smaller first, then the one containing the least
element of the symmetric difference. -/
def LexLt (S T : Finset ℕ) : Prop :=
  S.card < T.card ∨ (S.card = T.card ∧ ∃ i ∈ S, i ∉ T ∧ ∀ j < i, (j ∈ S ↔ j ∈ T))

/-- `S` is a canonical (least `w`-weight) member of the class `k`. -/
def IsCanon {κ : Type} (Elig : κ → Finset ℕ → Prop) (w : ℕ → ℕ) (k : κ) (S : Finset ℕ) : Prop :=
  Elig k S ∧ ∀ S', Elig k S' → setWt w S ≤ setWt w S'

end RingCSP.Cont
