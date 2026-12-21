module

public import RingCSP.HS.Rank

@[expose] public section

namespace RingCSPSpecHamSparse.ZDigraph

open Classical

variable {G : ZDigraph}

theorem A05_ceil_ge (n r : ℕ) (hr : 1 ≤ r) : n ≤ r * ((n + r - 1) / r) := by
  have h1 := Nat.div_add_mod (n + r - 1) r
  have h2 := Nat.mod_lt (n + r - 1) (show r > 0 by omega)
  generalize (n + r - 1) / r = q at h1 ⊢
  generalize (n + r - 1) % r = s at h1 h2
  generalize r * q = t at h1 ⊢
  omega

theorem A05_choose_le_pow (n r : ℕ) (hr : 1 ≤ r) (hnq : n ≤ r * ((n + r - 1) / r)) :
    n.choose r ≤ (3 * ((n + r - 1) / r)) ^ r := by
  generalize hq : (n + r - 1) / r = q at hnq ⊢
  have h1 : ((n.choose r : ℕ) : ℝ) ≤ (((r * q).choose r : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose r hnq)
  have h2 : (((r * q).choose r : ℕ) : ℝ) ≤ ((r : ℝ) * q) ^ r / (r.factorial : ℝ) := by
    have := Nat.choose_le_pow_div (α := ℝ) r (r * q)
    push_cast at this
    exact this
  have h3 : ((r : ℝ) * q) ^ r / (r.factorial : ℝ) = (q : ℝ) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
    rw [mul_pow]
    ring
  have h4 : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp 1 ^ r := by
    rw [Real.exp_one_pow]
    exact Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
  have h5 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h6 : Real.exp 1 ^ r ≤ 3 ^ r := pow_le_pow_left₀ (Real.exp_pos 1).le h5 r
  have hR : ((n.choose r : ℕ) : ℝ) ≤ (((3 * q) ^ r : ℕ) : ℝ) := by
    calc ((n.choose r : ℕ) : ℝ) ≤ (((r * q).choose r : ℕ) : ℝ) := h1
      _ ≤ ((r : ℝ) * q) ^ r / (r.factorial : ℝ) := h2
      _ = (q : ℝ) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := h3
      _ ≤ (q : ℝ) ^ r * Real.exp 1 ^ r := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ (q : ℝ) ^ r * 3 ^ r := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = (((3 * q) ^ r : ℕ) : ℝ) := by push_cast; rw [mul_pow]; ring
  exact_mod_cast hR

theorem choose_sq_mul_le (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    n.choose r ^ 2 * 4 ^ r ≤ alsxD n r ^ r := by
  have hnq := A05_ceil_ge n r hr
  have hC := A05_choose_le_pow n r hr hnq
  have hD : alsxD n r = 36 * ((n + r - 1) / r) ^ 2 := rfl
  rw [hD]
  generalize (n + r - 1) / r = q at hC ⊢
  have hA : n.choose r ^ 2 * 4 ^ r ≤ ((3 * q) ^ r) ^ 2 * 4 ^ r :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hC 2)
  have hB : ((3 * q) ^ r) ^ 2 * 4 ^ r = (36 * q ^ 2) ^ r := by
    rw [← pow_mul, mul_comm r 2, pow_mul, ← mul_pow]
    congr 1
    ring
  rw [hB] at hA
  exact hA

theorem card_Fam_le (hG : G.WellFormed) {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ G.n) :
    (G.Fam r).card ≤ alsxD G.n r ^ r := by
  set P := (Finset.range G.n).powersetCard r ×ˢ (Finset.range G.n).powersetCard r with hP
  have hsub : G.Fam r ⊆ P.biUnion
      (fun p => (G.Fam r).filter fun N => G.tails N = p.1 ∧ G.heads N = p.2) := by
    intro N hN
    have hN' := hN
    simp only [Fam, Finset.mem_filter, Finset.mem_powersetCard] at hN'
    obtain ⟨_, hconn⟩ := hN'
    obtain ⟨⟨hcard, hlt, hinjT, hinjH⟩, _⟩ := hconn
    have hT : G.tails N ⊆ Finset.range G.n := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (tl_lt hG (hlt j hj))
    have hH : G.heads N ⊆ Finset.range G.n := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (hd_lt hG (hlt j hj))
    have hTc : (G.tails N).card = r := by
      unfold tails
      rw [Finset.card_image_of_injOn hinjT, hcard]
    have hHc : (G.heads N).card = r := by
      unfold heads
      rw [Finset.card_image_of_injOn hinjH, hcard]
    rw [Finset.mem_biUnion]
    refine ⟨(G.tails N, G.heads N), ?_, ?_⟩
    · rw [hP, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      exact ⟨⟨hT, hTc⟩, ⟨hH, hHc⟩⟩
    · exact Finset.mem_filter.mpr ⟨hN, rfl, rfl⟩
  calc (G.Fam r).card
      ≤ (P.biUnion (fun p => (G.Fam r).filter fun N => G.tails N = p.1 ∧ G.heads N = p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, ((G.Fam r).filter fun N => G.tails N = p.1 ∧ G.heads N = p.2).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P, 4 ^ r :=
        Finset.sum_le_sum (fun p _ => card_Fam_ends_le hG r p.1 p.2)
    _ = P.card * 4 ^ r := by rw [Finset.sum_const, smul_eq_mul]
    _ = (G.n).choose r ^ 2 * 4 ^ r := by
        rw [hP, Finset.card_product, Finset.card_powersetCard, Finset.card_range]
        ring
    _ ≤ alsxD G.n r ^ r := choose_sq_mul_le G.n r hr hrn

end RingCSPSpecHamSparse.ZDigraph
