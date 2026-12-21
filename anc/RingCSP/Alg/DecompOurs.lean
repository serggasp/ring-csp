module

public import RingCSP.Alg.RectList
public import RingCSP.Alg.SubsetDP
public import RingCSP.Alg.Unrank
public import RingCSP.Rcsp.AmpDecomp

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp
open RingCSP.Rcsp.Cross

/-- The row piece `T_row`, on the numbered labels: the matching decomposition. -/
private theorem decompOurs_trow (lam x y u v : ℕ) :
    Trow (bitsOf lam x) (bitsOf lam y) (bitsOf lam u) (bitsOf lam v) =
      ∑ ℓ ∈ Finset.range (cntRow lam),
        tauRowN lam (unrankRow lam ℓ) x y * betaRowN lam (unrankRow lam ℓ) u v := by
  rw [Trow_eq_sum]
  refine Eq.trans (sum_unrankRow lam (fun ω => tauRow ω (bitsOf lam x) (bitsOf lam y) *
    betaRow ω (bitsOf lam u) (bitsOf lam v))).symm ?_
  apply Finset.sum_congr rfl
  intro ℓ _
  simp only [tauRowN_eq, betaRowN_eq]

/-- The column piece `T_col`, on the numbered labels: the matching decomposition. -/
private theorem decompOurs_tcol (lam x y u v : ℕ) :
    Tcol (bitsOf lam x) (bitsOf lam y) (bitsOf lam u) (bitsOf lam v) =
      ∑ ℓ ∈ Finset.range (cntCol lam),
        tauColN lam (unrankCol lam ℓ) x u * betaColN lam (unrankCol lam ℓ) y v := by
  rw [Tcol_eq_sum]
  refine Eq.trans (sum_unrankCol lam (fun ω => tauCol ω (bitsOf lam x) (bitsOf lam u) *
    betaCol ω (bitsOf lam y) (bitsOf lam v))).symm ?_
  apply Finset.sum_congr rfl
  intro ℓ _
  simp only [tauColN_eq, betaColN_eq]

theorem decomp_ours (g : ℕ) (dN : ℕ → ℕ → ℕ) (lam : ℕ) (σ : ℕ → Bool) (o : Bool) :
    Grid.Decomp (gridD g dN) o (fun q => rnkN g dN lam σ o (rectIdx q))
      (fun q => LfN g dN lam σ o (rectIdx q)) (fun q => RfN g dN lam σ o (rectIdx q))
      (Grid.pieceOf lam (fun q : Grid.Rect g => σ (rectIdx q))) := by
  unfold Grid.Decomp
  intro q x y u v hx hy hu hv
  dsimp only
  have hx' : x < d1N g dN (rectIdx q) := by rw [d1N_rectIdx]; exact hx
  have hy' : y < d2N g dN (rectIdx q) := by rw [d2N_rectIdx]; exact hy
  have hu' : u < d2N g dN (rectIdx q) := by rw [d2N_rectIdx]; exact hu
  have hv' : v < d1N g dN (rectIdx q) := by rw [d1N_rectIdx]; exact hv
  cases o <;> cases hs : σ (rectIdx q) <;>
    simp only [Grid.pieceOf, Grid.Prow, Grid.Pcol, rnkN, LfN, RfN, hs, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte]
  · -- `o = false`, `σ (rectIdx q) = false`: matching column pieces
    exact decompOurs_tcol lam x y u v
  · -- `o = false`, `σ (rectIdx q) = true`: row piece across a column cut
    exact (TrowN_eq lam x y u v).symm.trans
      (Grid.sum_label (d1N g dN (rectIdx q)) (d2N g dN (rectIdx q))
        (fun p r => TrowN lam p y r v) x u hx' hu').symm
  · -- `o = true`, `σ (rectIdx q) = false`: column piece across a row cut
    exact (TcolN_eq lam x y u v).symm.trans
      (Grid.sum_label (d1N g dN (rectIdx q)) (d2N g dN (rectIdx q))
        (fun p r => TcolN lam p r u v) x y hx' hy').symm
  · -- `o = true`, `σ (rectIdx q) = true`: matching row pieces
    exact decompOurs_trow lam x y u v

/-- With the cut `orientN g σ`, the computable ranks are Part A's `rnk` (so `one_le_rnk`,
`rnk_le`, `rnk_le_of_eq` apply). -/
theorem rnkN_eq_rnk (g : ℕ) (dN : ℕ → ℕ → ℕ) (lam : ℕ) (σ : ℕ → Bool) (q : Grid.Rect g) :
    rnkN g dN lam σ (orientN g σ) (rectIdx q) =
      Grid.rnk (gridD g dN) lam (fun q : Grid.Rect g => σ (rectIdx q)) q := by
  rw [orientN_eq]
  simp only [rnkN, Grid.rnk, d1N_rectIdx, d2N_rectIdx, card_Lrow_eq, card_Lcol_eq]

end RingCSP.Alg
