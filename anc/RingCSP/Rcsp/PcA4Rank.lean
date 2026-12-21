module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcA4Card
public import RingCSP.Rcsp.PcA0Choice
public import RingCSP.Rcsp.PiecesRank

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

theorem hch_le : ∃ Ch : ℕ, ∀ lam : ℕ, 1 ≤ lam → hch lam ≤ Ch * (lam + 1) ^ 2 := by
  obtain ⟨_, Ch, hP⟩ := RingCSP.Rcsp.pieces_rank
  exact ⟨Ch, fun lam hl =>
    (hP lam hl (hch lam) (hch_spec lam).1 (hch_spec lam).2.2).1⟩

private theorem PcA4Rank_clog_le (R : ℕ) (X : ℝ) (hX : 1 ≤ X) (hRX : (R : ℝ) ≤ X) :
    ((Nat.clog 2 R : ℕ) : ℝ) ≤ Real.logb 2 X + 1 := by
  have hlog0 : 0 ≤ Real.logb 2 X := Real.logb_nonneg (by norm_num) hX
  rcases le_or_gt R 1 with hR | hR
  · rw [Nat.clog_of_right_le_one hR]; push_cast; linarith
  · have hk := Nat.pow_pred_clog_lt_self 2 hR
    have hpos := Nat.clog_pos (by norm_num : 1 < 2) hR
    set k := Nat.clog 2 R with hkdef
    have h1 : ((2 : ℝ) ^ (k.pred : ℕ)) ≤ X := by
      have : ((2 ^ k.pred : ℕ) : ℝ) < R := by exact_mod_cast hk
      push_cast at this; linarith
    have h2 : Real.logb 2 ((2 : ℝ) ^ (k.pred : ℕ)) ≤ Real.logb 2 X :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
    have h3 : (k : ℝ) = (k.pred : ℕ) + 1 := by
      have : k = k.pred + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
      exact_mod_cast this
    linarith

theorem rank_bound : ∃ DP : ℕ, ∀ lam : ℕ, 1 ≤ lam → ∀ θ : ℕ, θ < 4 * hch lam + 1 →
    ((crP lam θ + ccP lam θ : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * lam + DP * phi lam := by
  obtain ⟨DP, _, hP⟩ := RingCSP.Rcsp.pieces_rank
  refine ⟨DP, fun lam hl θ hθ => ?_⟩
  have hs := hch_spec lam
  have key := (hP lam hl (hch lam) hs.1 hs.2.2).2 θ (4 * hch lam - θ) (by omega)
  set h := hch lam with hh
  have hs1 : -(2 * (h : ℤ)) ≤ sθ lam θ := by unfold sθ; rw [← hh]; omega
  have hs2 : sθ lam θ ≤ 2 * (h : ℤ) := by unfold sθ; rw [← hh]; omega
  have ha : (2 * (h : ℤ) + sθ lam θ).toNat = θ := by unfold sθ; rw [← hh]; omega
  have hb : (2 * (h : ℤ) - sθ lam θ).toNat = 4 * h - θ := by unfold sθ; rw [← hh]; omega
  have hR := card_RowIdx_le h (sθ lam θ) hs1 hs2
  have hC := card_ColIdx_le h (sθ lam θ) hs1 hs2
  rw [ha] at hR
  rw [hb] at hC
  have hp : ∀ n : ℕ, (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) * (pcount n : ℝ) := by
    intro n
    have : 1 ≤ pcount n := Fintype.card_pos
    have : (1 : ℝ) ≤ (pcount n : ℝ) := by exact_mod_cast this
    have : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by norm_cast; omega
    nlinarith
  have e1 := PcA4Rank_clog_le _ _ (hp θ) (by exact_mod_cast hR)
  have e2 := PcA4Rank_clog_le _ _ (hp (4 * h - θ)) (by exact_mod_cast hC)
  unfold crP ccP
  rw [← hh]
  push_cast at e1 e2 key ⊢
  linarith

end RingCSP.Rcsp.Pc
