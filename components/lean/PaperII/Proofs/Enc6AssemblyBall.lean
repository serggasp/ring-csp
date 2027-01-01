/-
`enc:assembly-fixed` (Paper II, Appendix A), the last claim: in a connected graph of maximum degree
`3`, every vertex has at most `3 · 2^r` vertices within distance `r` (sphere doubling), so there
are at most `3 · 2^R · n` pairs at distance less than `R`.
Does not depend on `TandonHyp`.
-/
import PaperII.Spec.Batch6

namespace PaperII.Batch6.AsmBall

open SimpleGraph

open Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The sphere of radius `j` around `a`. -/
noncomputable def sph (G : SimpleGraph (Fin n)) (a : Fin n) (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun b => G.dist a b = j

section
variable (hG : G.Connected) (hdeg : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ 3)
include hG

lemma sph_zero (a : Fin n) : (sph G a 0).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro b hb b' hb'
  simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
  rw [← (hG.dist_eq_zero_iff).mp hb, (hG.dist_eq_zero_iff).mp hb']

lemma sph_pred {a b : Fin n} {j : ℕ} (hb : G.dist a b = j + 1) :
    ∃ c, G.Adj c b ∧ G.dist a c = j := by
  obtain ⟨p, hp⟩ := (hG.preconnected b a).exists_walk_length_eq_dist
  rw [SimpleGraph.dist_comm, hb] at hp
  cases p with
  | nil => simp at hp
  | @cons _ c _ hbc q =>
    simp only [Walk.length_cons] at hp
    refine ⟨c, hbc.symm, le_antisymm ?_ ?_⟩
    · rw [SimpleGraph.dist_comm]; have := SimpleGraph.dist_le q; omega
    · have h1 := hG.dist_triangle (u := a) (v := c) (w := b)
      rw [hb, dist_eq_one_iff_adj.mpr hbc.symm] at h1
      omega

include hdeg

omit hG in
lemma sph_one (a : Fin n) : (sph G a 1).card ≤ 3 := by
  refine (Finset.card_le_card ?_).trans (hdeg a)
  intro b hb
  simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact dist_eq_one_iff_adj.mp hb

lemma sph_succ (a : Fin n) {j : ℕ} (hj : 1 ≤ j) :
    (sph G a (j + 1)).card ≤ 2 * (sph G a j).card := by
  have hsub : sph G a (j + 1) ⊆ (sph G a j).biUnion fun c =>
      (Finset.univ.filter (G.Adj c)).filter fun b => G.dist a b = j + 1 := by
    intro b hb
    simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨c, hcb, hc⟩ := sph_pred hG hb
    simp only [sph, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨c, hc, hcb, hb⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro c hc
  simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  obtain ⟨c', hc'c, hc'⟩ := sph_pred hG (show G.dist a c = (j - 1) + 1 by omega)
  have hs : (Finset.univ.filter (G.Adj c)).filter (fun b => G.dist a b = j + 1) ⊆
      (Finset.univ.filter (G.Adj c)).erase c' := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine Finset.mem_erase.mpr ⟨fun he => ?_, by simpa using hb.1⟩
    rw [he, hc'] at hb; omega
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_erase_of_mem (by simpa using hc'c.symm)]
  have := hdeg c; omega

lemma sph_bound (a : Fin n) (r : ℕ) : (sph G a (r + 1)).card ≤ 3 * 2 ^ r := by
  induction r with
  | zero => simpa using sph_one hdeg a
  | succ r ih =>
    have := sph_succ hG hdeg a (j := r + 1) (by omega)
    rw [pow_succ]; omega

lemma ball_bound (a : Fin n) (r : ℕ) :
    (Finset.univ.filter fun b => G.dist a b ≤ r).card + 2 ≤ 3 * 2 ^ r := by
  induction r with
  | zero =>
    have : (Finset.univ.filter fun b => G.dist a b ≤ 0) = sph G a 0 := by
      ext b; simp [sph]
    rw [this]; have := sph_zero hG a; simp; omega
  | succ r ih =>
    have hs : (Finset.univ.filter fun b => G.dist a b ≤ r + 1) ⊆
        (Finset.univ.filter fun b => G.dist a b ≤ r) ∪ sph G a (r + 1) := by
      intro b hb
      simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hb ⊢
      omega
    have h1 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have h2 := sph_bound hG hdeg a r
    rw [pow_succ]; omega

/-- **At most `3 · 2^R · n` pairs at distance less than `R`.** -/
theorem pairs_bound (R : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun e => G.dist e.1 e.2 < R).card ≤
      3 * 2 ^ R * n := by
  have hs : ((Finset.univ : Finset (Fin n × Fin n)).filter fun e => G.dist e.1 e.2 < R) ⊆
      Finset.univ.biUnion fun a => ({a} : Finset (Fin n)) ×ˢ
        (Finset.univ.filter fun b => G.dist a b ≤ R) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_filter]
    exact ⟨e.1, rfl, he.le⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ a, (({a} : Finset (Fin n)) ×ˢ (Finset.univ.filter fun b => G.dist a b ≤ R)).card
      ≤ ∑ _a : Fin n, 3 * 2 ^ R := by
        apply Finset.sum_le_sum; intro a _
        rw [Finset.card_product, Finset.card_singleton, one_mul]
        have := ball_bound hG hdeg a R; omega
    _ = 3 * 2 ^ R * n := by simp [mul_comm]

end

end PaperII.Batch6.AsmBall
