module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

theorem HGHigh_card (G : Hyp V) (k Δ : ℕ) (hG : ∀ E ∈ G, E.card ≤ k) :
    (univ.filter fun v => Δ < deg G v).card * (Δ + 1) ≤ k * G.card := by
  have hsum : ∑ v : V, deg G v = ∑ E ∈ G, E.card := by
    unfold deg
    simp only [card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro E _
    simp
  have h1 : ∑ v ∈ univ.filter (fun v => Δ < deg G v), (Δ + 1)
      ≤ ∑ v ∈ univ.filter (fun v => Δ < deg G v), deg G v :=
    Finset.sum_le_sum fun v hv => (mem_filter.1 hv).2
  have h2 : ∑ v ∈ univ.filter (fun v => Δ < deg G v), deg G v ≤ ∑ v : V, deg G v :=
    Finset.sum_le_sum_of_subset (subset_univ _)
  have h3 : ∑ E ∈ G, E.card ≤ ∑ E ∈ G, k := Finset.sum_le_sum fun E hE => hG E hE
  rw [Finset.sum_const, smul_eq_mul] at h1
  rw [Finset.sum_const, smul_eq_mul] at h3
  rw [hsum] at h2
  calc (univ.filter fun v => Δ < deg G v).card * (Δ + 1)
      ≤ ∑ v ∈ univ.filter (fun v => Δ < deg G v), deg G v := h1
    _ ≤ ∑ E ∈ G, E.card := h2
    _ ≤ G.card * k := h3
    _ = k * G.card := Nat.mul_comm _ _

end RingCSP.Sparse
