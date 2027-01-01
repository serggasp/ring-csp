/-
Paper II, Appendix A, Part G, `enc:assembly` (support): counting the ends of walks of bounded
total mass in a graph with a weighted degree bound.
-/
import Mathlib

namespace PaperII.Batch8.G.Enc8AsmPot

open Finset

variable {α : Type*} (G : SimpleGraph α) (m : α → ℕ)

/-- The ends of the walks from `u` of total mass at most `M`. -/
def Er (u : α) (M : ℕ) : Set α := {p | ∃ w : G.Walk u p, (w.support.map m).sum ≤ M}

lemma head_le_sum {u p : α} (w : G.Walk u p) : m u ≤ (w.support.map m).sum := by
  cases w with
  | nil => simp
  | cons h w' => simp

lemma Er_sub {u : α} {M : ℕ} (hu : m u ≤ M) (Nb : α → Finset α)
    (hNb : ∀ u w, G.Adj u w → w ∈ Nb u) :
    Er G m u M ⊆ {u} ∪ ⋃ w ∈ (Nb u).filter (fun w => m w ≤ M - m u), Er G m w (M - m u) := by
  intro p ⟨W, hW⟩
  cases W with
  | nil => exact Or.inl rfl
  | cons h W' =>
    right
    rename_i w
    have hs : ((SimpleGraph.Walk.cons h W').support.map m).sum = m u + (W'.support.map m).sum := by
      simp
    rw [hs] at hW
    have h1 := head_le_sum G m W'
    simp only [Set.mem_iUnion, mem_filter]
    exact ⟨w, ⟨hNb _ _ h, by omega⟩, W', by omega⟩

/-- **Walk counting.** -/
theorem Er_bound (hm : ∀ a, 1 ≤ m a) (Nb : α → Finset α) (hNb : ∀ u w, G.Adj u w → w ∈ Nb u)
    (X : ℕ) (hX : 4 ≤ X)
    (hsum : ∀ u D, ∑ w ∈ (Nb u).filter (fun w => m w ≤ D), (X : ℝ) ^ (D - m w) ≤ 3 / 4 * X ^ D) :
    ∀ M u, (Er G m u M).Finite ∧ (Er G m u M).ncard ≤ X ^ (M - m u) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro u
  by_cases hu : m u ≤ M
  · have hsub := Er_sub G m hu Nb hNb
    have hlt : M - m u < M := by have := hm u; omega
    have hfin : ({u} ∪ ⋃ w ∈ (Nb u).filter (fun w => m w ≤ M - m u),
        Er G m w (M - m u)).Finite := by
      refine (Set.finite_singleton u).union ?_
      exact Set.Finite.biUnion (Finset.finite_toSet _) fun w _ => (ih _ hlt w).1
    refine ⟨hfin.subset hsub, ?_⟩
    refine (Set.ncard_le_ncard hsub hfin).trans ((Set.ncard_union_le _ _).trans ?_)
    rw [Set.ncard_singleton]
    have h2 := Finset.set_ncard_biUnion_le ((Nb u).filter (fun w => m w ≤ M - m u))
      (fun w => Er G m w (M - m u))
    have h3 : ∑ w ∈ (Nb u).filter (fun w => m w ≤ M - m u), (Er G m w (M - m u)).ncard ≤
        ∑ w ∈ (Nb u).filter (fun w => m w ≤ M - m u), X ^ (M - m u - m w) :=
      sum_le_sum fun w _ => (ih _ hlt w).2
    have h4 : ((∑ w ∈ (Nb u).filter (fun w => m w ≤ M - m u), X ^ (M - m u - m w) : ℕ) : ℝ) ≤
        3 / 4 * (X : ℝ) ^ (M - m u) := by
      push_cast; exact hsum u (M - m u)
    set D := M - m u
    rcases Nat.eq_zero_or_pos D with hD | hD
    · have hemp : (Nb u).filter (fun w => m w ≤ D) = ∅ := by
        ext w; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _; have := hm w; omega
      have h5 : (⋃ w ∈ (Nb u).filter (fun w => m w ≤ D), Er G m w D).ncard = 0 := by
        rw [hemp]; simp
      rw [h5, hD]; simp
    · have hX4 : (4 : ℝ) ≤ (X : ℝ) ^ D := by
        have : (4 : ℝ) ≤ X := by exact_mod_cast hX
        calc (4 : ℝ) ≤ X := this
          _ = (X : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (X : ℝ) ^ D := pow_le_pow_right₀ (by linarith) hD
      have h6 : ((1 + ∑ w ∈ (Nb u).filter (fun w => m w ≤ D), X ^ (D - m w) : ℕ) : ℝ) ≤
          (X : ℝ) ^ D := by
        push_cast at h4 ⊢; linarith
      have h7 : 1 + ∑ w ∈ (Nb u).filter (fun w => m w ≤ D), X ^ (D - m w) ≤ X ^ D := by
        exact_mod_cast h6
      omega
  · have hE : Er G m u M = ∅ := by
      ext p
      simp only [Er, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_le]
      intro W
      have := head_le_sum G m W
      omega
    rw [hE]; simp

end PaperII.Batch8.G.Enc8AsmPot
