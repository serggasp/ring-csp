module

public import RingCSP.Alg.RectList
public import RingCSP.Rcsp.AmpRelabel
public import RingCSP.Rcsp.AmpDecomp
public import RingCSP.Rcsp.GridCopy
public import RingCSP.Rcsp.GridLinear

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp

variable {R : Type} [CommRing R]

theorem ZNF_eq_sum_sigma (g : ℕ) (dN : ℕ → ℕ → ℕ) (lam : ℕ)
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < gridD g dN e)
    (hdle : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → gridD g dN e ≤ 2 ^ lam)
    (env : NFO (g * g) (toSym2 (g * g) dN) → R) :
    ZNF (g * g) (toSym2 (g * g) dN) R env =
      ∑ k ∈ Finset.range (2 ^ nRect g),
        Grid.ZC hd (Grid.pieceOf lam (fun q => k.testBit (rectIdx q))) R
          (fun o => gmap (toSym2 (g * g) dN) o R env) := by
  classical
  have hA : ZNF (g * g) (toSym2 (g * g) dN) R env
      = Grid.ZC hd Grid.Tnat R (fun o => gmap (toSym2 (g * g) dN) o R env) :=
    (Z_grid_eq_ZNF _ R env).symm.trans (Grid.ZC_Tnat hd R _).symm
  calc ZNF (g * g) (toSym2 (g * g) dN) R env
      = Grid.ZC hd Grid.Tnat R (fun o => gmap (toSym2 (g * g) dN) o R env) := hA
    _ = Grid.ZC hd (fun q x y u v => Grid.Prow lam q x y u v + Grid.Pcol lam q x y u v) R
          (fun o => gmap (toSym2 (g * g) dN) o R env) :=
        Grid.ZC_congr hd (Grid.Tnat_eq_piece_add (gridD g dN) (lam := lam) hdle) R _
    _ = ∑ σ : Grid.Rect g → Bool, Grid.ZC hd (Grid.pieceOf lam σ) R
          (fun o => gmap (toSym2 (g * g) dN) o R env) := by
        rw [Grid.ZC_add hd (Grid.Prow lam) (Grid.Pcol lam) R _]
        rfl
    _ = ∑ k ∈ Finset.range (2 ^ nRect g), Grid.ZC hd (Grid.pieceOf lam
          (fun q => k.testBit (rectIdx q))) R (fun o => gmap (toSym2 (g * g) dN) o R env) :=
        (sum_rect_bool g _).symm

end RingCSP.Alg
