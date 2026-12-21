module

public import RingCSP.UnifSeg.SRankP
public import RingCSP.Unif.UZAmpOK
public import RingCSP.Unif.PcUSpec

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

private theorem STabP_pow_mono {a b : ℕ} (lam : ℕ) (h : a ≤ b) :
    (2 : ℤ) ^ (2 ^ (a * lam)) ≤ 2 ^ (2 ^ (b * lam)) :=
  pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h))

/-- **G00b.** One constant `c₀` for the values, the counts and the paper-form rank bound. -/
theorem tab_propsP (c1 : ℕ) (hc1 : C1OK c1) : ∃ c₀ DP : ℕ, ∀ lam : ℕ, 1 ≤ lam →
    (piecesTab c1 lam).lam = lam ∧
    PiecesProps c₀ DP lam (piecesTab c1 lam).N (piecesTab c1 lam).Af (piecesTab c1 lam).crf
      (piecesTab c1 lam).ccf (piecesTab c1 lam).frf (piecesTab c1 lam).hrf (piecesTab c1 lam).fcf
      (piecesTab c1 lam).hcf ∧
    RankP c₀ lam (piecesTab c1 lam).N (piecesTab c1 lam).crf (piecesTab c1 lam).ccf := by
  obtain ⟨c₀, DP, hU⟩ := tab_props c1 hc1
  obtain ⟨c, hc⟩ := pieces_rank_paper
  refine ⟨max c₀ c, DP, fun lam hlam => ?_⟩
  obtain ⟨hL, hP⟩ := hU lam hlam
  refine ⟨hL, ?_, ?_⟩
  · exact {
      one_le_n := hP.one_le_n
      n_le := hP.n_le.trans (Nat.pow_le_pow_right (by omega : 0 < 2 * lam) (le_max_left c₀ c))
      sum_eq := hP.sum_eq
      c_le := hP.c_le
      row_eq := hP.row_eq
      col_eq := hP.col_eq
      A_bd := fun θ hθ x y u v =>
        (hP.A_bd θ hθ x y u v).trans (STabP_pow_mono lam (le_max_left c₀ c))
      fr_bd := fun θ hθ a b ℓ =>
        (hP.fr_bd θ hθ a b ℓ).trans (STabP_pow_mono lam (le_max_left c₀ c))
      hr_bd := fun θ hθ a b ℓ =>
        (hP.hr_bd θ hθ a b ℓ).trans (STabP_pow_mono lam (le_max_left c₀ c))
      fc_bd := fun θ hθ a b ℓ =>
        (hP.fc_bd θ hθ a b ℓ).trans (STabP_pow_mono lam (le_max_left c₀ c))
      hc_bd := fun θ hθ a b ℓ =>
        (hP.hc_bd θ hθ a b ℓ).trans (STabP_pow_mono lam (le_max_left c₀ c)) }
  · have hEq := hc1 lam hlam
    obtain ⟨hN, hE⟩ := hEq
    rw [hL] at hN
    unfold RankP
    intro θ hθ
    have hθ' : θ < 4 * Pc.hch lam + 1 := by rw [← hN]; exact hθ
    have hcr : (piecesTab c1 lam).crf θ = Pc.crP lam θ := by
      rw [(hE θ hθ).1, hL]
      unfold crU Pc.crP
      rw [length_rowL]
    have hcc : (piecesTab c1 lam).ccf θ = Pc.ccP lam θ := by
      rw [(hE θ hθ).2.1, hL]
      unfold ccU Pc.ccP
      rw [length_colL]
    have hlam1 : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
    have hlog : 0 ≤ Real.logb 2 (2 * (lam : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    have hcast : (c : ℝ) ≤ ((max c₀ c : ℕ) : ℝ) := Nat.cast_le.2 (le_max_right c₀ c)
    have hr := hc lam hlam θ hθ'
    rw [hcr, hcc]
    nlinarith [mul_le_mul_of_nonneg_right hcast hlog]

end RingCSP.UnifSeg
