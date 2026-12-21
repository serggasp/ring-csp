module

public import RingCSP.UnifSeg.SegDefs

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

variable {lam mu : ℕ}

private lemma segBits_key (hm : 1 ≤ mu) (hml : mu ≤ lam) :
    nSeg lam mu = (lam + mu - 1) / mu ∧ 1 ≤ nSeg lam mu ∧
      (nSeg lam mu - 1) * mu < lam ∧ lam ≤ nSeg lam mu * mu := by
  have h1 : (lam + mu - 1) / mu * mu ≤ lam + mu - 1 := Nat.div_mul_le_self _ _
  have h2 : lam + mu - 1 < (lam + mu - 1) / mu * mu + mu := Nat.lt_div_mul_add (by omega)
  have h3 : 1 ≤ (lam + mu - 1) / mu := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hs : nSeg lam mu = (lam + mu - 1) / mu := by
    unfold nSeg; omega
  refine ⟨hs, by omega, ?_, ?_⟩
  · rw [hs, Nat.sub_mul, one_mul]; omega
  · rw [hs]; omega

private lemma segBits_modsum (mu a : ℕ) : ∀ n : ℕ,
    ∑ t ∈ Finset.range n, a / 2 ^ (t * mu) % 2 ^ mu * 2 ^ (t * mu) = a % 2 ^ (n * mu)
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Finset.sum_range_succ, segBits_modsum mu a n, add_mul, one_mul, pow_add, Nat.mod_mul]
    ring

/-- **G01.** -/
theorem nSeg_pos (lam mu : ℕ) : 1 ≤ nSeg lam mu := by
  unfold nSeg; omega

theorem segLen_pos (lam l0 : ℕ) : 1 ≤ segLen lam l0 := by
  unfold segLen; omega

theorem segLen_le (l0 : ℕ) (h : 1 ≤ lam) : segLen lam l0 ≤ lam := by
  unfold segLen; omega

theorem segLen_le_l0 (lam : ℕ) {l0 : ℕ} (h : 1 ≤ l0) : segLen lam l0 ≤ l0 := by
  unfold segLen; omega

theorem nSeg_segLen_eq_one {l0 : ℕ} (h : lam ≤ l0) : nSeg lam (segLen lam l0) = 1 := by
  unfold nSeg segLen
  rcases Nat.eq_zero_or_pos lam with rfl | hl
  · simp
  · have : max 1 (min lam l0) = lam := by omega
    rw [this]
    have : (lam + lam - 1) / lam = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    omega

/-- `s ≤ 2λ/λ₀` when `λ₀ ≤ λ` (so the constant of `ampSeg_arith` does not depend on `x₀`). -/
theorem nSeg_segLen_le {l0 : ℕ} (h1 : 1 ≤ l0) (h : l0 ≤ lam) :
    (nSeg lam (segLen lam l0) : ℝ) * l0 ≤ 2 * lam := by
  have hmu : segLen lam l0 = l0 := by unfold segLen; omega
  rw [hmu]
  obtain ⟨-, -, h3, -⟩ := segBits_key (lam := lam) (mu := l0) h1 h
  have : nSeg lam l0 * l0 ≤ 2 * lam := by
    have := Nat.sub_one_mul (nSeg lam l0) l0
    have := nSeg_pos lam l0
    omega
  exact_mod_cast this

theorem nSeg_le (h : 1 ≤ mu) : nSeg lam mu ≤ max 1 lam := by
  unfold nSeg
  have : (lam + mu - 1) / mu ≤ lam := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have : lam ≤ mu * lam := Nat.le_mul_of_pos_left _ (by omega)
    omega
  omega

theorem segW_pos (hl : 1 ≤ lam) (hm : 1 ≤ mu) (hml : mu ≤ lam) {t : ℕ} (ht : t < nSeg lam mu) :
    1 ≤ segW lam mu t := by
  obtain ⟨-, -, h3, -⟩ := segBits_key hm hml
  unfold segW; split_ifs <;> omega

theorem segW_le (hm : 1 ≤ mu) (hml : mu ≤ lam) (t : ℕ) : segW lam mu t ≤ mu := by
  obtain ⟨-, h2, -, h4⟩ := segBits_key hm hml
  have := Nat.sub_one_mul (nSeg lam mu) mu
  unfold segW; split_ifs <;> omega

theorem sum_segW (hm : 1 ≤ mu) (hml : mu ≤ lam) :
    ∑ t ∈ Finset.range (nSeg lam mu), segW lam mu t = lam := by
  obtain ⟨-, h2, h3, -⟩ := segBits_key hm hml
  obtain ⟨n, hn⟩ : ∃ n, nSeg lam mu = n + 1 := ⟨nSeg lam mu - 1, by omega⟩
  rw [hn, Finset.sum_range_succ]
  have hlast : segW lam mu n = lam - n * mu := by
    unfold segW; rw [ite_eq_right (by omega), hn]; simp
  have hrest : ∑ t ∈ Finset.range n, segW lam mu t = n * mu := by
    rw [Finset.sum_congr rfl (g := fun _ => mu)]
    · simp
    · intro t ht; rw [Finset.mem_range] at ht
      unfold segW; rw [ite_eq_left (by omega)]
  rw [hn] at h3; simp at h3
  rw [hlast, hrest]; omega

theorem segW_last (hm : 1 ≤ mu) (hml : mu ≤ lam) :
    segW lam mu (nSeg lam mu - 1) = lam - (nSeg lam mu - 1) * mu := by
  have := nSeg_pos lam mu
  unfold segW; rw [ite_eq_right (by omega)]

theorem segW_of_lt {t : ℕ} (ht : t + 1 < nSeg lam mu) : segW lam mu t = mu := by
  unfold segW; rw [ite_eq_left ht]

theorem segBits_lt (a t : ℕ) : segBits lam mu a t < 2 ^ segW lam mu t := by
  unfold segBits; split_ifs
  · exact Nat.mod_lt _ (by positivity)
  · positivity

theorem segBits_recon (hm : 1 ≤ mu) (hml : mu ≤ lam) {a : ℕ} (ha : a < 2 ^ lam) :
    ∑ t ∈ Finset.range (nSeg lam mu), segBits lam mu a t * 2 ^ (t * mu) = a := by
  obtain ⟨-, h2, h3, -⟩ := segBits_key hm hml
  obtain ⟨n, hn⟩ : ∃ n, nSeg lam mu = n + 1 := ⟨nSeg lam mu - 1, by omega⟩
  rw [hn, Finset.sum_range_succ]
  rw [hn] at h3; simp only [Nat.add_sub_cancel] at h3
  have hrest : ∑ t ∈ Finset.range n, segBits lam mu a t * 2 ^ (t * mu) =
      ∑ t ∈ Finset.range n, a / 2 ^ (t * mu) % 2 ^ mu * 2 ^ (t * mu) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    unfold segBits; rw [ite_eq_left (by omega), segW_of_lt (by omega)]
  have hlast : segBits lam mu a n = a / 2 ^ (n * mu) := by
    unfold segBits
    rw [ite_eq_left (by omega)]
    have hw : segW lam mu n = lam - n * mu := by
      unfold segW; rw [ite_eq_right (by omega), hn]; simp
    rw [hw]
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    calc a < 2 ^ lam := ha
      _ = 2 ^ (lam - n * mu + n * mu) := by congr 1; omega
  rw [hrest, segBits_modsum, hlast]
  exact Nat.mod_add_div' a _

theorem segBits_inj (hm : 1 ≤ mu) (hml : mu ≤ lam) {x v : ℕ} (hx : x < 2 ^ lam)
    (hv : v < 2 ^ lam) : x = v ↔ ∀ t < nSeg lam mu, segBits lam mu x t = segBits lam mu v t := by
  constructor
  · rintro rfl _ _; rfl
  · intro h
    rw [← segBits_recon hm hml hx, ← segBits_recon hm hml hv]
    exact Finset.sum_congr rfl fun t ht => by rw [h t (Finset.mem_range.mp ht)]

end RingCSP.UnifSeg
