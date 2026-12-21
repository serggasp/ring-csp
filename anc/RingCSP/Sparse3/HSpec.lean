module

public import RingCSP.Sparse3.HLDefs
public import RingCSP.SpecSparsify2

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.Sparse RingCSP.Sparse2

/-- The input hypergraph of `PropHypergraphSparsifyTM`. -/
def HsWF (N k : ℕ) (H : List (List ℕ)) : Prop :=
  ∀ E ∈ H, E ≠ [] ∧ E.toFinset.card ≤ k ∧ ∀ v ∈ E, v < N

/-- The properties of the list `L` (those of `PropHypergraphSparsifyTM`, and the structure used by
phase 2f). -/
def HsListSpec (N k s : ℕ) (H : List (List ℕ)) (L : List (List ℕ × List (List ℕ))) : Prop :=
  (L.length : ℝ) ≤ (2 : ℝ) ^ ((N + k : ℝ) / s) ∧
  (∀ x ∈ L, x.1.Pairwise (· < ·) ∧ (∀ v ∈ x.1, v < N) ∧ x.2.Nodup ∧
    (∀ E ∈ x.2, E ≠ [] ∧ E.Pairwise (· < ·) ∧ E.length ≤ k ∧ (∀ v ∈ E, v < N) ∧
      Disjoint E.toFinset x.1.toFinset) ∧
    (x.2.length : ℝ) ≤ hsGamma k (1 / (s : ℝ)) * (N + k) ∧
    ∀ v, (x.2.filter fun E => v ∈ E).length ≤ hsDelta k (1 / (s : ℝ))) ∧
  (∀ I : Finset ℕ, I ⊆ range N →
    ((∀ E ∈ H, ¬ E.toFinset ⊆ I) ↔
      ∃ x ∈ L, x.1.toFinset ⊆ I ∧ ∀ E ∈ x.2, ¬ E.toFinset ⊆ I \ x.1.toFinset)) ∧
  (∀ (I : Finset ℕ) (i j : ℕ) (hi : i < L.length) (hj : j < L.length), I ⊆ range N →
    L[i].1.toFinset ⊆ I → (∀ E ∈ L[i].2, ¬ E.toFinset ⊆ I \ L[i].1.toFinset) →
    L[j].1.toFinset ⊆ I → (∀ E ∈ L[j].2, ¬ E.toFinset ⊆ I \ L[j].1.toFinset) → i = j)

/-- The step budget of the first-stage candidate `S`. -/
def rowCost (hc : HCtx) (hP : List (List ℕ)) (S : List ℕ) : ℕ :=
  (t1N (hcN hc) (hcK hc) + 1) * ((combList (hcC hc) (min (hcK hc) (hcC hc))).length + 3) +
    match row1L hc hP S with
    | none => 0
    | some g => 2 ^ (hsHiL (hcDl hc) g).length * (hcN hc + 3)

/-- The input length of `PropHypergraphSparsifyTM`. -/
def hsInLen (N k s i : ℕ) (H : List (List ℕ)) : ℕ :=
  (RingCSPSpecUniform.encNats (N :: k :: s :: i :: hgNats H)).length

end RingCSP.Sparse3
