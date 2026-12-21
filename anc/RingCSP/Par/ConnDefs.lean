module

public import RingCSP.Par.ParDefs

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecParity

variable {n : ℕ}

/-- The ordered pairs of adjacent vertices. -/
noncomputable def adjPairs (G : SimpleGraph (Fin n)) : List (Fin n × Fin n) := by
  classical
  exact (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (G.Adj u v)).map fun v => (u, v)

/-- The pairs `(u, v)` with `u ∈ N[v]`. -/
noncomputable def closedPairs (G : SimpleGraph (Fin n)) : List (Fin n × Fin n) := by
  classical
  exact (List.finRange n).flatMap fun v =>
    ((List.finRange n).filter fun u => decide (u = v ∨ G.Adj u v)).map fun u => (u, v)

/-- Variable `i·n + v` of `Fin (a·n)` for `i < a`. -/
def vIdx (a i : ℕ) (hi : i < a) (v : Fin n) : Fin (a * n) :=
  ⟨i * n + v, by
    have hv := v.isLt
    calc i * n + v < i * n + n := by omega
      _ = (i + 1) * n := by ring
      _ ≤ a * n := Nat.mul_le_mul_right _ hi⟩

/-- The clauses common to the three formulas, on `Fin (a·n)` with `x_v = vIdx a 0`,
`c_v = vIdx a 1`. -/
noncomputable def baseClauses (a : ℕ) (ha : 2 ≤ a) (G : SimpleGraph (Fin n)) (r : Fin n) :
    List (List (Fin (a * n) × Bool)) :=
  let x := vIdx a 0 (by omega)
  let c := vIdx a 1 (by omega)
  [[(x r, true)], [(c r, false)]] ++
    (List.finRange n).map (fun v => [(x v, true), (c v, false)]) ++
    (adjPairs G).map (fun p => [(x p.1, false), (x p.2, false), (c p.1, false), (c p.2, true)])

/-- The formula for connected dominating sets with root `r`. -/
noncomputable def cdsClauses (G : SimpleGraph (Fin n)) (r : Fin n) :
    List (List (Fin (3 * n) × Bool)) :=
  baseClauses 3 (by norm_num) G r ++
    (closedPairs G).map (fun p => [(vIdx 3 0 (by norm_num) p.1, false),
      (vIdx 3 2 (by norm_num) p.2, false)])

/-- The formula for connected vertex covers with root `r`. -/
noncomputable def cvcClauses (G : SimpleGraph (Fin n)) (r : Fin n) :
    List (List (Fin (2 * n) × Bool)) :=
  baseClauses 2 le_rfl G r ++
    (adjPairs G).map (fun p => [(vIdx 2 0 (by norm_num) p.1, true),
      (vIdx 2 0 (by norm_num) p.2, true)])

/-- The formula for Steiner trees with terminals `R` and root `r`. -/
noncomputable def stClauses (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (r : Fin n) :
    List (List (Fin (2 * n) × Bool)) := by
  classical
  exact baseClauses 2 le_rfl G r ++
    ((List.finRange n).filter (· ∈ R)).map (fun v => [(vIdx 2 0 (by norm_num) v, true)])

theorem vIdx_zero_injective (a : ℕ) (ha : 0 < a) :
    Function.Injective (vIdx (n := n) a 0 ha) := by
  intro u v h
  simp only [vIdx, Fin.mk.injEq, zero_mul, zero_add] at h
  exact Fin.ext h

/-- The formula of problem `p` with root `r`, as an input of `cor:parity-isolation`. -/
noncomputable def kForm (G : SimpleGraph (Fin n)) (r : Fin n) : ConnProb n → PInst n
  | .cds => ⟨3 * n, cdsClauses G r, vIdx 3 0 (by norm_num), vIdx_zero_injective 3 (by norm_num)⟩
  | .cvc => ⟨2 * n, cvcClauses G r, vIdx 2 0 (by norm_num), vIdx_zero_injective 2 (by norm_num)⟩
  | .steiner R => ⟨2 * n, stClauses G R r, vIdx 2 0 (by norm_num),
      vIdx_zero_injective 2 (by norm_num)⟩

/-- `v` is dominated by `X`. -/
def Dominated (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (v : Fin n) : Prop :=
  v ∈ X ∨ ∃ u ∈ X, G.Adj u v

/-- `a(X)`: the number of vertices not dominated by `X`. -/
noncomputable def undom (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => ¬ Dominated G X v).card

/-- `cc(G[X])`: the number of connected components of `G[X]`. -/
noncomputable def ccount (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : ℕ :=
  Nat.card (G.induce (X : Set (Fin n))).ConnectedComponent

/-- The connected-problems algorithm, from an algorithm `AP` for `cor:parity-isolation` with
`k = 4`, `b = 3`: a constant run (result `0`) if the empty set is a solution, otherwise the runs of
`AP` on the formula of every root `r`. -/
noncomputable def connAlg (AP : (n W : ℕ) → PInst n → PAlg n) (n W : ℕ)
    (G : SimpleGraph (Fin n)) (p : ConnProb n) : PAlg n := by
  classical
  exact if IsSolution G p ∅ then [⟨0, 1, [.one]⟩]
    else (List.finRange n).flatMap fun r => AP n W (kForm G r p)

end RingCSP.Par
