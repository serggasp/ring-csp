module

public import RingCSP.SpecSteps
public import RingCSP.Steps.S16BitsUA
public import RingCSP.Steps.S17BitsUF
public import RingCSP.Unif.UKC1
public import RingCSP.Unif.UPTabEqTop
public import RingCSP.Unif.UPTabPolyPieces
public import RingCSP.UnifSeg.STabP

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc RingCSP.Unif

theorem lemPieces : LemPieces := by
  obtain ⟨c1, hc1⟩ := exists_C1OK
  obtain ⟨cQ, cq, hcq, hQ⟩ := piecesTabQ_eq c1
  obtain ⟨cA, hA⟩ := bitsU_A
  obtain ⟨cF, hF⟩ := bitsU_F
  obtain ⟨d0, DP, hP⟩ := RingCSP.UnifSeg.tab_propsP c1 hc1
  obtain ⟨K, hKA, hKF⟩ : ∃ K : ℕ, cA ≤ K ∧ cF ≤ K :=
    ⟨max cA cF, le_max_left _ _, le_max_right _ _⟩
  refine ⟨cq + d0 + K + 1, by omega, fun p => piecesTabQ c1 cQ p.1 p.2,
    polyT_piecesTabQ c1 cQ, ?_⟩
  intro lam hlam pad hpad
  have hpad' : 2 ^ (cq * lam) ≤ pad.length :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))) hpad
  dsimp only
  rw [hQ pad lam hpad']
  obtain ⟨hL, hPP, hR⟩ := hP lam hlam
  obtain ⟨hN, hE⟩ := hc1 lam hlam
  rw [hL] at hN
  have hlog : 0 ≤ Real.logb 2 (2 * (lam : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by
      have : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
      linarith)
  have hd : (d0 : ℝ) ≤ ((cq + d0 + K + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have hB : (2 : ℤ) ^ ((lam + 1) ^ K) < 2 ^ ((2 * lam) ^ (cq + d0 + K + 1)) := by
    apply pow_lt_pow_right₀ (by norm_num)
    calc (lam + 1) ^ K ≤ (2 * lam) ^ K := Nat.pow_le_pow_left (by omega) K
      _ < (2 * lam) ^ (K + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      _ ≤ (2 * lam) ^ (cq + d0 + K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmA : (2 : ℤ) ^ ((lam + 1) ^ cA) ≤ 2 ^ ((lam + 1) ^ K) :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) hKA)
  have hmF : (2 : ℤ) ^ ((lam + 1) ^ cF) ≤ 2 ^ ((lam + 1) ^ K) :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) hKF)
  have hθN : ∀ θ < (piecesTab c1 lam).N, θ < 4 * hch lam + 1 := fun θ hθ => by rw [← hN]; exact hθ
  unfold PiecesTable
  refine ⟨hL, hPP.one_le_n, ?_, hPP.sum_eq, hPP.row_eq, hPP.col_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hPP.n_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · intro θ hθ
    have h1 := hR θ hθ
    have hd' := mul_le_mul_of_nonneg_right hd hlog
    exact h1.trans (by linarith)
  · intro θ hθ x y u v
    rw [(hE θ hθ).2.2.1 x y u v, hL]
    exact lt_of_le_of_lt ((hA lam hlam θ (hθN θ hθ) x y u v).trans hmA) hB
  · intro θ hθ a b ℓ
    rw [(hE θ hθ).2.2.2.1 a b ℓ, hL]
    exact lt_of_le_of_lt ((hF lam hlam θ (hθN θ hθ) a b ℓ).1.trans hmF) hB
  · intro θ hθ a b ℓ
    rw [(hE θ hθ).2.2.2.2.1 a b ℓ, hL]
    exact lt_of_le_of_lt ((hF lam hlam θ (hθN θ hθ) a b ℓ).2.1.trans hmF) hB
  · intro θ hθ a b ℓ
    rw [(hE θ hθ).2.2.2.2.2.1 a b ℓ, hL]
    exact lt_of_le_of_lt ((hF lam hlam θ (hθN θ hθ) a b ℓ).2.2.1.trans hmF) hB
  · intro θ hθ a b ℓ
    rw [(hE θ hθ).2.2.2.2.2.2 a b ℓ, hL]
    exact lt_of_le_of_lt ((hF lam hlam θ (hθN θ hθ) a b ℓ).2.2.2.trans hmF) hB

end RingCSP.Steps
