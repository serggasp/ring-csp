module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcA2Sum
public import RingCSP.Rcsp.PcA3Row
public import RingCSP.Rcsp.PcA3Col
public import RingCSP.Rcsp.PcA4Rank
public import RingCSP.Rcsp.PcBt4Bits

@[expose] public section

namespace RingCSP.Rcsp

open MvPolynomial

open Pc in
private theorem PcA5Spec_n_le (Ch c₁ lam : ℕ) (hlam : 1 ≤ lam) (h : hch lam ≤ Ch * (lam + 1) ^ 2) :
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

open Pc in
theorem pieces_spec : ∃ c₀ DP : ℕ, PiecesSpec c₀ DP := by
  obtain ⟨DP, hDP⟩ := rank_bound
  obtain ⟨Ch, hCh⟩ := hch_le
  obtain ⟨c₁, hc₁⟩ := pieces_bits
  refine ⟨c₁ + 4 * Ch + 3, DP, fun lam hlam => ?_⟩
  have hmono : (2 : ℤ) ^ (2 ^ (c₁ * lam)) ≤ 2 ^ (2 ^ ((c₁ + 4 * Ch + 3) * lam)) :=
    pow_le_pow_right₀ (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
  exact ⟨{
    n := 4 * hch lam + 1
    one_le_n := by omega
    n_le := PcA5Spec_n_le Ch c₁ lam hlam (hCh lam hlam)
    A := fun θ => Apc lam θ
    cr := fun θ => crP lam θ
    cc := fun θ => ccP lam θ
    fr := fun θ => frP lam θ
    hr := fun θ => hrP lam θ
    fc := fun θ => fcP lam θ
    hc := fun θ => hcP lam θ
    sum_eq := fun x y u v hx hy hu hv => by
      rw [← Apc_sum lam x y u v hx hy hu hv]
      exact Fin.sum_univ_eq_sum_range (fun θ => Apc lam θ x y u v) _
    c_le := fun θ => hDP lam hlam θ θ.2
    row_eq := fun θ x y u v hx hy hu hv => Apc_row lam θ x y u v hx hy hu hv
    col_eq := fun θ x y u v hx hy hu hv => Apc_col lam θ x y u v hx hy hu hv
    A_bd := fun θ x y u v => (hc₁ lam hlam θ θ.2 0 0 0 x y u v).1.trans hmono
    fr_bd := fun θ a b ℓ => (hc₁ lam hlam θ θ.2 a b ℓ 0 0 0 0).2.1.trans hmono
    hr_bd := fun θ a b ℓ => (hc₁ lam hlam θ θ.2 a b ℓ 0 0 0 0).2.2.1.trans hmono
    fc_bd := fun θ a b ℓ => (hc₁ lam hlam θ θ.2 a b ℓ 0 0 0 0).2.2.2.1.trans hmono
    hc_bd := fun θ a b ℓ => (hc₁ lam hlam θ θ.2 a b ℓ 0 0 0 0).2.2.2.2.trans hmono }⟩

end RingCSP.Rcsp
