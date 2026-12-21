module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem HGStage1_geom (x : ℝ) (hx : 2 ≤ x) (k : ℕ) (hk : 2 ≤ k) :
    ∑ j ∈ Finset.Icc 2 k, x ^ (j - 1) ≤ 2 * x ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num
    linarith
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1)]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : 0 ≤ x ^ m := pow_nonneg (by linarith) m
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ]
    nlinarith

theorem HGStage1_card {W : Type} [Fintype W] [DecidableEq W] (k : ℕ) (p : ℚ) (hk : 2 ≤ k)
    (hp0 : 0 < p) (hp : p ≤ 1 / 2) (C : Finset W) (G : Hyp W)
    (hG : ∀ E ∈ G, 2 ≤ E.card ∧ E.card ≤ k) (hw : pw p G ≤ p * C.card) :
    ((((univ \ C).image fun v => ({v} : Finset W)) ∪ G).card : ℝ) ≤
      3 * (1 / (p : ℝ)) ^ (k - 1) * Fintype.card W := by
  have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hphalf : (p : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hp
    push_cast at this
    exact this
  set x : ℝ := 1 / (p : ℝ) with hxdef
  have hpx : (p : ℝ) * x = 1 := by
    rw [hxdef]; field_simp
  have hx2 : 2 ≤ x := by
    rw [hxdef, le_div_iff₀ hp0']; linarith
  have hx0 : 0 ≤ x := by linarith
  have hP1 : 1 ≤ x ^ (k - 1) := one_le_pow₀ (by linarith)
  set A : Finset (Finset W) := (univ \ C).image fun v => ({v} : Finset W) with hA
  have hAcard : (A.card : ℝ) ≤ Fintype.card W := by
    rw [hA, Finset.card_image_of_injective _ Finset.singleton_injective]
    exact_mod_cast Finset.card_le_univ _
  have hdisj : Disjoint A G := by
    rw [Finset.disjoint_left]
    intro E hE hEG
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hE
    have h2 := (hG _ hEG).1
    rw [Finset.card_singleton] at h2
    omega
  have hcard : (A ∪ G).card = A.card + G.card := Finset.card_union_of_disjoint hdisj
  have hGfib : G.card = ∑ j ∈ Finset.Icc 2 k, (G.filter fun E => E.card = j).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro E hE
    exact Finset.mem_Icc.2 (hG E hE)
  have hc : ∀ j ∈ Finset.Icc 2 k,
      ((G.filter fun E => E.card = j).card : ℝ) ≤ C.card * x ^ (j - 1) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1.trans' (by norm_num)
    have h1 : pw p (G.filter fun E => E.card = j) =
        ((G.filter fun E => E.card = j).card : ℚ) * p ^ j := by
      have hsum : ∑ E ∈ G.filter (fun E => E.card = j), p ^ E.card =
          ∑ E ∈ G.filter (fun E => E.card = j), p ^ j :=
        Finset.sum_congr rfl fun E hE => by rw [(Finset.mem_filter.1 hE).2]
      unfold pw
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have h2 : pw p (G.filter fun E => E.card = j) ≤ pw p G :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun E _ _ => pow_nonneg hp0.le _)
    have h3 : ((G.filter fun E => E.card = j).card : ℚ) * p ^ j ≤ p * C.card := by
      rw [← h1]; exact h2.trans hw
    have h4 : ((G.filter fun E => E.card = j).card : ℝ) * (p : ℝ) ^ j ≤ (p : ℝ) * C.card := by
      exact_mod_cast h3
    have hpow : (p : ℝ) ^ j * x ^ j = 1 := by rw [← mul_pow, hpx, one_pow]
    have hxj : x ^ j = x ^ (j - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hj1]
    calc ((G.filter fun E => E.card = j).card : ℝ)
        = ((G.filter fun E => E.card = j).card : ℝ) * ((p : ℝ) ^ j * x ^ j) := by
          rw [hpow, mul_one]
      _ = (((G.filter fun E => E.card = j).card : ℝ) * (p : ℝ) ^ j) * x ^ j := by ring
      _ ≤ ((p : ℝ) * C.card) * x ^ j :=
          mul_le_mul_of_nonneg_right h4 (pow_nonneg hx0 _)
      _ = C.card * x ^ (j - 1) := by
          rw [hxj]; linear_combination ((C.card : ℝ) * x ^ (j - 1)) * hpx
  have hsum : ((G.card : ℕ) : ℝ) ≤ C.card * ∑ j ∈ Finset.Icc 2 k, x ^ (j - 1) := by
    rw [hGfib, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hc
  have hCW : (C.card : ℝ) ≤ Fintype.card W := by
    exact_mod_cast Finset.card_le_univ C
  have hS0 : 0 ≤ ∑ j ∈ Finset.Icc 2 k, x ^ (j - 1) :=
    Finset.sum_nonneg fun j _ => pow_nonneg hx0 _
  have hW0 : (0 : ℝ) ≤ Fintype.card W := by positivity
  have hg := HGStage1_geom x hx2 k hk
  rw [hcard]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hCW hS0, mul_le_mul_of_nonneg_left hg hW0,
    le_mul_of_one_le_left hW0 hP1]

end RingCSP.Sparse
