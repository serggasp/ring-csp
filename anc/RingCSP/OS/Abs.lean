module

public import RingCSP.OS.Defs

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

/-- A clause as a set of literals. -/
abbrev FCl : Type := Finset Lit

/-- A formula as a set of clauses. -/
abbrev Fm : Type := Finset FCl

/-- An assignment satisfies a set formula. -/
def SatF (a : ℕ → Bool) (F : Fm) : Prop := ∀ C ∈ F, ∃ l ∈ C, satLit a l

/-- `deg_c(H)`: the number of width-`c` clauses containing `H`. -/
def deg (F : Fm) (c : ℕ) (H : FCl) : ℕ := (F.filter fun C => C.card = c ∧ H ⊆ C).card

/-- `(spar-violation)`: `H` is a nonempty proper subset of some width-`c` clause and
`deg_c(H) ≥ M^{c − |H|}`. -/
def Viol (M : ℕ) (F : Fm) (c : ℕ) (H : FCl) : Prop :=
  H.Nonempty ∧ H.card < c ∧ 0 < deg F c H ∧ M ^ (c - H.card) ≤ deg F c H

/-- The branching rule's choice: a violation with the smallest `c`, then the largest `|H|`. -/
def Chosen (M : ℕ) (F : Fm) (c : ℕ) (H : FCl) : Prop :=
  Viol M F c H ∧ (∀ c' H', Viol M F c' H' → c ≤ c') ∧ (∀ H', Viol M F c H' → H'.card ≤ H.card)

/-- The selected clauses: width `c`, containing `H`. -/
def sel (F : Fm) (c : ℕ) (H : FCl) : Fm := F.filter fun C => C.card = c ∧ H ⊆ C

/-- The inclusion-minimal clauses (antichain normalisation). -/
def minimals (X : Fm) : Fm := X.filter fun C => ∀ D ∈ X, D ⊆ C → D = C

/-- The unit clauses `{¬ℓ}`, `ℓ ∈ H`. -/
def units (H : FCl) : Fm := H.image fun l => {negL l}

/-- Child `A`: `G ∧ H`, normalised. -/
def kidA (F : Fm) (c : ℕ) (H : FCl) : Fm := minimals (F \ sel F c H ∪ {H})

/-- Child `B`: `G ∧ ⋀ P_a ∧ ⋀ ¬ℓ`, normalised. -/
def kidB (F : Fm) (c : ℕ) (H : FCl) : Fm :=
  minimals (F \ sel F c H ∪ (sel F c H).image (· \ H) ∪ units H)

/-- The clause contains no literal together with its negation. -/
def nontaut (C : FCl) : Prop := ∀ l ∈ C, negL l ∉ C

instance (C : FCl) : Decidable (nontaut C) := by unfold nontaut; infer_instance

/-- A normalised `k`-CNF on `n` declared variables (as sets). -/
def Good (n k : ℕ) (F : Fm) : Prop :=
  (∀ C ∈ F, ∀ D ∈ F, D ⊆ C → D = C) ∧ (∀ C ∈ F, nontaut C) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < n) ∧
    ∀ C ∈ F, C.card ≤ k

/-- A path of length `d` of the tree with thresholds `M^j`: from a good root, every step takes
child `B` (`b t = true`) or `A` for a chosen `(c, H)`. -/
def IsPath (M n k : ℕ) (F : ℕ → Fm) (b : ℕ → Bool) (d : ℕ) : Prop :=
  Good n k (F 0) ∧ ∀ t < d, ∃ c H, Chosen M (F t) c H ∧
    F (t + 1) = if b t then kidB (F t) c H else kidA (F t) c H

/-- The clauses inserted at step `t`. -/
def ins (F : ℕ → Fm) (t : ℕ) : Fm := F (t + 1) \ F t

/-- The clauses deleted at step `t`. -/
def del (F : ℕ → Fm) (t : ℕ) : Fm := F t \ F (t + 1)

/-- The clauses of width `j`. -/
def wid (j : ℕ) (X : Fm) : Fm := X.filter fun C => C.card = j

/-- The marked clauses present after `t` steps: inserted by a step and still present. -/
def marked (F : ℕ → Fm) : ℕ → Fm
  | 0 => ∅
  | t + 1 => (marked F t ∩ F (t + 1)) ∪ ins F t

/-- `T_j` after `t` steps: the number of width-`j` insertions. -/
def Tins (F : ℕ → Fm) (j t : ℕ) : ℕ := ∑ s ∈ Finset.range t, (wid j (ins F s)).card

/-- `D_j` after `t` steps: the number of deletions of marked width-`j` clauses. -/
def Dl (F : ℕ → Fm) (j t : ℕ) : ℕ := ∑ s ∈ Finset.range t, (wid j (marked F s ∩ del F s)).card

/-! ## Lists and sets -/

/-- The set formula of a list formula. -/
def rep (G : CNF) : Fm := (G.map List.toFinset).toFinset

/-- A normalised list formula: clauses without repeated literals and with pairwise different
literal sets, an antichain, no tautology. -/
def NormalL (G : CNF) : Prop :=
  (∀ C ∈ G, C.Nodup) ∧ (G.map List.toFinset).Nodup ∧
    (∀ C ∈ rep G, ∀ D ∈ rep G, D ⊆ C → D = C) ∧ ∀ C ∈ rep G, nontaut C

end RingCSP.OS
