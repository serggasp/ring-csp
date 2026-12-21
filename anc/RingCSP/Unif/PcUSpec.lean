module

public import RingCSP.Unif.PcUSum
public import RingCSP.Unif.PcURow
public import RingCSP.Unif.PcUCol
public import RingCSP.Unif.PcUBits
public import RingCSP.Rcsp.PcA4Rank

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc

private theorem PcUSpec_n_le (Ch c₁ lam : ℕ) (hlam : 1 ≤ lam) (h : hch lam ≤ Ch * (lam + 1) ^ 2) :
    4 * hch lam + 1 ≤ (2 * lam) ^ (c₁ + 4 * Ch + 3) := by
  have h1 : lam + 1 ≤ 2 * lam := by omega
  have h2 : 2 ≤ 2 * lam := by omega
  have hK : 4 * Ch + 1 < 2 ^ (4 * Ch + 1) := Nat.lt_two_pow_self
  have e : (2 * lam) ^ (c₁ + 4 * Ch + 3) =
      (2 * lam) ^ 2 * ((2 * lam) ^ (4 * Ch + 1) * (2 * lam) ^ c₁) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h3 : (lam + 1) ^ 2 ≤ (2 * lam) ^ 2 := Nat.pow_le_pow_left h1 2
  have h4 : 2 ^ (4 * Ch + 1) ≤ (2 * lam) ^ (4 * Ch + 1) := Nat.pow_le_pow_left h2 _
  have h5 : 1 ≤ (2 * lam) ^ c₁ := Nat.one_le_pow _ _ (by omega)
  have h6 : 1 ≤ (lam + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  rw [e]
  calc 4 * hch lam + 1 ≤ (lam + 1) ^ 2 * (4 * Ch + 1) := by nlinarith
    _ ≤ (2 * lam) ^ 2 * ((2 * lam) ^ (4 * Ch + 1) * 1) := by
        rw [mul_one]; exact Nat.mul_le_mul h3 (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h5)

/-- **PU06.** `lem:pieces` (adapted) for the explicit enumeration. -/
theorem piecesU_props : ∃ c₀ DP : ℕ, ∀ lam : ℕ, 1 ≤ lam →
    PiecesProps c₀ DP lam (4 * hch lam + 1) (ApcU lam) (crU lam) (ccU lam) (frU lam) (hrU lam)
      (fcU lam) (hcU lam) := by
  obtain ⟨DP, hDP⟩ := rank_bound
  obtain ⟨Ch, hCh⟩ := hch_le
  obtain ⟨c₁, hc₁⟩ := piecesU_bits
  refine ⟨c₁ + 4 * Ch + 3, DP, fun lam hlam => ?_⟩
  have hmono : (2 : ℤ) ^ (2 ^ (c₁ * lam)) ≤ 2 ^ (2 ^ ((c₁ + 4 * Ch + 3) * lam)) :=
    pow_le_pow_right₀ (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
  have hcr : ∀ θ, crU lam θ = crP lam θ := fun θ => by
    unfold crU crP; rw [length_rowL]
  have hcc : ∀ θ, ccU lam θ = ccP lam θ := fun θ => by
    unfold ccU ccP; rw [length_colL]
  exact {
    one_le_n := by omega
    n_le := PcUSpec_n_le Ch c₁ lam hlam (hCh lam hlam)
    sum_eq := fun x y u v hx hy hu hv => ApcU_sum lam x y u v hx hy hu hv
    c_le := fun θ hθ => by
      rw [hcr θ, hcc θ]
      exact hDP lam hlam θ hθ
    row_eq := fun θ _ x y u v hx hy hu hv => ApcU_row lam θ x y u v hx hy hu hv
    col_eq := fun θ _ x y u v hx hy hu hv => ApcU_col lam θ x y u v hx hy hu hv
    A_bd := fun θ hθ x y u v => (hc₁ lam hlam θ hθ 0 0 0 x y u v).1.trans hmono
    fr_bd := fun θ hθ a b ℓ => (hc₁ lam hlam θ hθ a b ℓ 0 0 0 0).2.1.trans hmono
    hr_bd := fun θ hθ a b ℓ => (hc₁ lam hlam θ hθ a b ℓ 0 0 0 0).2.2.1.trans hmono
    fc_bd := fun θ hθ a b ℓ => (hc₁ lam hlam θ hθ a b ℓ 0 0 0 0).2.2.2.1.trans hmono
    hc_bd := fun θ hθ a b ℓ => (hc₁ lam hlam θ hθ a b ℓ 0 0 0 0).2.2.2.2.trans hmono }

/-- **PU06.** A table with the values of the `U` pieces has the same properties. -/
theorem PTab.props_of_eqU {c₀ DP : ℕ} (t : PTab) (ht : t.EqU)
    (hU : PiecesProps c₀ DP t.lam (4 * hch t.lam + 1) (ApcU t.lam) (crU t.lam) (ccU t.lam)
      (frU t.lam) (hrU t.lam) (fcU t.lam) (hcU t.lam)) :
    PiecesProps c₀ DP t.lam t.N t.Af t.crf t.ccf t.frf t.hrf t.fcf t.hcf := by
  obtain ⟨hN, hE⟩ := ht
  have hlt : ∀ θ, θ < t.N → θ < 4 * hch t.lam + 1 := fun θ h => by rw [← hN]; exact h
  have hsum : ∀ x y u v : ℕ, ∑ θ ∈ Finset.range t.N, t.Af θ x y u v =
      ∑ θ ∈ Finset.range t.N, ApcU t.lam θ x y u v := fun x y u v =>
    Finset.sum_congr rfl fun θ hθ => (hE θ (Finset.mem_range.1 hθ)).2.2.1 x y u v
  exact {
    one_le_n := by rw [hN]; exact hU.one_le_n
    n_le := by rw [hN]; exact hU.n_le
    sum_eq := fun x y u v hx hy hu hv => by
      rw [hsum, hN]
      exact hU.sum_eq x y u v hx hy hu hv
    c_le := fun θ hθ => by
      obtain ⟨h1, h2, -⟩ := hE θ hθ
      rw [h1, h2]
      exact hU.c_le θ (hlt θ hθ)
    row_eq := fun θ hθ x y u v hx hy hu hv => by
      obtain ⟨h1, -, h3, h4, h5, -⟩ := hE θ hθ
      rw [h3 x y u v]
      simp only [h1, h4, h5]
      exact hU.row_eq θ (hlt θ hθ) x y u v hx hy hu hv
    col_eq := fun θ hθ x y u v hx hy hu hv => by
      obtain ⟨-, h2, h3, -, -, h6, h7⟩ := hE θ hθ
      rw [h3 x y u v]
      simp only [h2, h6, h7]
      exact hU.col_eq θ (hlt θ hθ) x y u v hx hy hu hv
    A_bd := fun θ hθ x y u v => by
      rw [(hE θ hθ).2.2.1 x y u v]
      exact hU.A_bd θ (hlt θ hθ) x y u v
    fr_bd := fun θ hθ a b ℓ => by
      rw [(hE θ hθ).2.2.2.1 a b ℓ]
      exact hU.fr_bd θ (hlt θ hθ) a b ℓ
    hr_bd := fun θ hθ a b ℓ => by
      rw [(hE θ hθ).2.2.2.2.1 a b ℓ]
      exact hU.hr_bd θ (hlt θ hθ) a b ℓ
    fc_bd := fun θ hθ a b ℓ => by
      rw [(hE θ hθ).2.2.2.2.2.1 a b ℓ]
      exact hU.fc_bd θ (hlt θ hθ) a b ℓ
    hc_bd := fun θ hθ a b ℓ => by
      rw [(hE θ hθ).2.2.2.2.2.2 a b ℓ]
      exact hU.hc_bd θ (hlt θ hθ) a b ℓ }

end RingCSP.Unif
