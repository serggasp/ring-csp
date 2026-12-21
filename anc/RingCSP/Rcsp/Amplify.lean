module

public import RingCSP.Rcsp.GridCopy
public import RingCSP.Rcsp.GridLinear
public import RingCSP.Rcsp.AmpDecomp
public import RingCSP.Rcsp.AmpSigma
public import RingCSP.Rcsp.AmpRelabel
public import RingCSP.Rcsp.AmpArith
public import RingCSP.Rcsp.OracleSum

@[expose] public section

namespace RingCSP.Rcsp

/-- Pull a diagonal-edge domain on `Fin (K^6 * K^6)` back to the grid `Cell (K^6)`. -/
private def dpull (K : ℕ) (d : Sym2 (Fin (K ^ 6 * K ^ 6)) → ℕ) : Sym2 (Grid.Cell (K ^ 6)) → ℕ :=
  fun E => d (E.map finProdFinEquiv)

/-- The grid partition function has a program of the stated length. -/
private theorem grid_cost (K : ℕ) (hK : 2 ≤ K) (e κ : ℝ) (hA : Achievable K e κ) (lam : ℕ)
    (hlam : 1 ≤ lam) (d : Sym2 (Grid.Cell (K ^ 6)) → ℕ)
    (hd : ∀ E : Sym2 (Grid.Cell (K ^ 6)), ¬ E.IsDiag → 0 < d E)
    (hdle : ∀ E : Sym2 (Grid.Cell (K ^ 6)), ¬ E.IsDiag → d E ≤ 2 ^ lam) :
    OCost (Grid.gridGI d).Z
      (2 ^ Fintype.card (Grid.Rect (K ^ 6)) * (Grid.ampTerm K (K ^ 6) lam e κ + 1) + 1) := by
  have hsum : OCost (OVal.sum (Finset.univ : Finset (Grid.Rect (K ^ 6) → Bool))
      (fun σ => Grid.ZC hd (Grid.pieceOf lam σ)))
      (Finset.univ.card * (Grid.ampTerm K (K ^ 6) lam e κ + 1) + 1) :=
    cost_sum _ _ _ (fun σ _ => Grid.cost_ZC_sigma K hK hA lam hlam d hd hdle σ)
  have hcard : (Finset.univ : Finset (Grid.Rect (K ^ 6) → Bool)).card
      = 2 ^ Fintype.card (Grid.Rect (K ^ 6)) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  rw [hcard] at hsum
  have h1 : OVal.Eq (Grid.ZC hd Grid.Tnat)
      (Grid.ZC hd (fun q x y u v => Grid.Prow lam q x y u v + Grid.Pcol lam q x y u v)) :=
    Grid.ZC_congr hd (Grid.Tnat_eq_piece_add d hdle)
  have h2 : OVal.Eq (Grid.ZC hd (fun q x y u v => Grid.Prow lam q x y u v + Grid.Pcol lam q x y u v))
      (OVal.sum (Finset.univ : Finset (Grid.Rect (K ^ 6) → Bool))
        (fun σ => Grid.ZC hd (Grid.pieceOf lam σ))) :=
    Grid.ZC_add hd (Grid.Prow lam) (Grid.Pcol lam)
  have h3 : OVal.Eq (OVal.sum (Finset.univ : Finset (Grid.Rect (K ^ 6) → Bool))
      (fun σ => Grid.ZC hd (Grid.pieceOf lam σ))) (Grid.ZC hd Grid.Tnat) := by
    intro R _ env
    exact ((h1 R env).trans (h2 R env)).symm
  have hZ := OCost.congr hsum h3
  exact OCost.congr hZ (Grid.ZC_Tnat hd)

/-- The amplified normal form on `M = K^6 * K^6` constraints. -/
private theorem amplify_aux (K : ℕ) (hK : 2 ≤ K) (e κ : ℝ) (hA : Achievable K e κ) (M : ℕ) (hM : M = K ^ 6 * K ^ 6) (lam : ℕ)
    (hlam : 1 ≤ lam) (d : Sym2 (Fin M) → ℕ)
    (hd : ∀ E : Sym2 (Fin M), ¬ E.IsDiag → 1 ≤ d E ∧ d E ≤ 2 ^ lam) :
    OCost (ZNF M d)
      (3 * (2 ^ Fintype.card (Grid.Rect (K ^ 6)) * (Grid.ampTerm K (K ^ 6) lam e κ + 1) + 1) + 2) := by
  subst hM
  have hdp : ∀ E : Sym2 (Grid.Cell (K ^ 6)), ¬ E.IsDiag →
      1 ≤ dpull K d E ∧ dpull K d E ≤ 2 ^ lam := by
    intro E hE
    apply hd
    rw [Sym2.isDiag_map finProdFinEquiv.injective]
    exact hE
  have hdpos : ∀ E : Sym2 (Grid.Cell (K ^ 6)), ¬ E.IsDiag → 0 < dpull K d E := by
    intro E hE
    have := (hdp E hE).1
    omega
  have hdle : ∀ E : Sym2 (Grid.Cell (K ^ 6)), ¬ E.IsDiag → dpull K d E ≤ 2 ^ lam :=
    fun E hE => (hdp E hE).2
  have hG := grid_cost K hK e κ hA lam hlam (dpull K d) hdpos hdle
  exact cost_ZNF_of_grid (K ^ 6) d _ hG

theorem amplify (K : ℕ) (hK : 2 ≤ K) (e κ : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hκ : 1 ≤ κ)
    (hA : Achievable K e κ) :
    Achievable (K ^ 12) ((rho + 3 / K) * e + 1 / K)
      (κ * (2 : ℝ) ^ (2 * ((K ^ 12 : ℕ) : ℝ) ^ 2)) := by
  unfold Achievable
  intro lam hlam d hd
  have hN : Fintype.card (Grid.Rect (K ^ 6)) ≤ (K ^ 6) ^ 4 := by
    calc Fintype.card (Grid.Rect (K ^ 6))
        ≤ Fintype.card ((Fin (K ^ 6) × Fin (K ^ 6)) × (Fin (K ^ 6) × Fin (K ^ 6))) :=
          Fintype.card_subtype_le _
      _ = (K ^ 6) ^ 4 := by
          simp only [Fintype.card_prod, Fintype.card_fin]
          ring
  exact OCost.mono (amplify_aux K hK e κ hA (K ^ 12) (by ring) lam hlam d hd)
    (amp_arith K hK lam hlam e κ he he1 hκ _ hN)

end RingCSP.Rcsp
