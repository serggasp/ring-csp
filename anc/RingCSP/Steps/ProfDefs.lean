module

public import RingCSP.SpecSteps

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps

variable {n g ℓ : ℕ}

/-- One setting for every group. -/
abbrev Fam (grp : Fin n → Fin g) (ℓ : ℕ) : Type := (a : Fin g) → GAsg grp a × Finset (Obj n ℓ)

/-- The objects of `M` of kind `κ` with the test `{a, b}`. -/
def TestSet (hg : 0 < g) (grp : Fin n → Fin g) (κ : ℕ) (a b : Fin g) (M : Finset (Obj n ℓ)) :
    Finset (Obj n ℓ) :=
  M.filter fun o => kind o = κ ∧ ord a b ∈ tests hg grp o

/-- Consistent choice of settings. -/
def Consistent (hg : 0 < g) (grp : Fin n → Fin g) (fam : Fam grp ℓ) : Prop :=
  ∀ a b : Fin g, a ≠ b → ∀ κ < 2, TestSet hg grp κ a b (fam a).2 = TestSet hg grp κ b a (fam b).2

/-- The family of `φ` and `Pm`. -/
def famOf (hg : 0 < g) (grp : Fin n → Fin g) (φ : Asg n) (Pm : Finset (Obj n ℓ)) : Fam grp ℓ :=
  fun a => (fun v => φ v.1, Pm.filter fun o => a ∈ touch hg grp o)

/-- The objects of a tuple `(Π₀, Π_j)`. -/
def pmOf (P₀ : Finset (Clause n)) (P : Fin ℓ → Finset (Clause n)) : Finset (Obj n ℓ) :=
  P₀.image Sum.inl ∪ univ.biUnion fun j => (P j).image fun E => Sum.inr (E, j)

/-- The number of marked objects of kind `κ`. -/
def nKind (κ : ℕ) (Pm : Finset (Obj n ℓ)) : ℕ := (Pm.filter fun o => kind o = κ).card

end RingCSP.Steps
