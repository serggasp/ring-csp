module

public import RingCSP.Rcsp.AmpIota
public import RingCSP.Rcsp.AmpSArith
public import RingCSP.Rcsp.GridSum
public import RingCSP.Rcsp.GridCopy
public import RingCSP.Rcsp.GridLinear
public import RingCSP.Rcsp.AmpRelabel
public import RingCSP.Rcsp.OracleSum

@[expose] public section

namespace RingCSP.Rcsp

/-- Both diagonals of a rectangle are non-diagonal edges, so their domain sizes are at most `2^lam`. -/
private theorem amplifyS_diag_le (g lam : ℕ) (d' : Sym2 (Grid.Cell g) → ℕ)
    (hdle : ∀ E : Sym2 (Grid.Cell g), ¬ E.IsDiag → d' E ≤ 2 ^ lam) (q : Grid.Rect g) :
    Grid.d1 d' q ≤ 2 ^ lam ∧ Grid.d2 d' q ≤ 2 ^ lam := by
  have hi : q.i < q.i' := q.2.1
  constructor
  · apply hdle
    rw [Sym2.mk_isDiag_iff]
    intro h
    have h1 := congrArg Prod.fst h
    simp [Grid.Rect.corner, Grid.Rect.i, Grid.Rect.i'] at h1
    exact absurd h1 (ne_of_lt hi)
  · apply hdle
    rw [Sym2.mk_isDiag_iff]
    intro h
    have h1 := congrArg Prod.fst h
    simp [Grid.Rect.corner, Grid.Rect.i, Grid.Rect.i'] at h1
    exact absurd h1 (ne_of_lt hi)

theorem amplifyS (c₀ DP : ℕ) (hPS : PiecesSpec c₀ DP) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (K g : ℕ) (e D ζ : ℝ), 2 ≤ K → K ≤ g → 0 ≤ e → e ≤ 1 → 0 ≤ D → 0 < ζ → ζ ≤ 1 / 32 →
    1 / (g : ℝ) ≤ ζ → (c₀ : ℝ) ≤ (g : ℝ) ^ 4 / K →
    2 * (g : ℝ) * K * Real.exp (-(ζ ^ 2 * g / (4 * K))) < 1 →
    AchievableS K e D →
    AchievableS (g * g) ((1 / Real.sqrt 2 + 8 * ζ) * e + 4 / K) (C * (g : ℝ) ^ 4 * (D + 1)) := by
  obtain ⟨C, hC1, hC⟩ := amplifyS_arith c₀ DP
  refine ⟨C, hC1, ?_⟩
  intro K g e D ζ hK hKg he0 he1 hD hζ0 hζ1 hζg hc0 hG2 hA
  unfold AchievableS
  intro lam hlam d hd
  obtain ⟨pd⟩ := hPS lam hlam
  have hdp : ∀ E : Sym2 (Grid.Cell g), ¬ E.IsDiag →
      1 ≤ d (E.map finProdFinEquiv) ∧ d (E.map finProdFinEquiv) ≤ 2 ^ lam := by
    intro E hE
    apply hd
    rw [Sym2.isDiag_map finProdFinEquiv.injective]
    exact hE
  have hd0 : ∀ E : Sym2 (Grid.Cell g), ¬ E.IsDiag → 0 < d (E.map finProdFinEquiv) := by
    intro E hE
    have := (hdp E hE).1
    omega
  have hdle : ∀ E : Sym2 (Grid.Cell g), ¬ E.IsDiag → d (E.map finProdFinEquiv) ≤ 2 ^ lam :=
    fun E hE => (hdp E hE).2
  have hdiag := amplifyS_diag_le g lam (fun E => d (E.map finProdFinEquiv)) hdle
  -- the pieces on the copy ranges
  have hcong : ∀ (q : Grid.Rect g) (x y u v : ℕ),
      x < Grid.d1 (fun E => d (E.map finProdFinEquiv)) q →
      y < Grid.d2 (fun E => d (E.map finProdFinEquiv)) q →
      u < Grid.d2 (fun E => d (E.map finProdFinEquiv)) q →
      v < Grid.d1 (fun E => d (E.map finProdFinEquiv)) q →
      (Grid.Tnat : Grid.Pieces g) q x y u v
        = (fun (q : Grid.Rect g) (x y u v : ℕ) => ∑ θ, pd.A θ x y u v) q x y u v := by
    intro q x y u v hx hy hu hv
    have hx' : x < 2 ^ lam := lt_of_lt_of_le hx (hdiag q).1
    have hy' : y < 2 ^ lam := lt_of_lt_of_le hy (hdiag q).2
    have hu' : u < 2 ^ lam := lt_of_lt_of_le hu (hdiag q).2
    have hv' : v < 2 ^ lam := lt_of_lt_of_le hv (hdiag q).1
    simp only [Grid.Tnat]
    rw [pd.sum_eq x y u v hx' hy' hu' hv']
  have h1 : OVal.Eq (Grid.ZC (d := fun E => d (E.map finProdFinEquiv)) hd0 Grid.Tnat)
      (Grid.ZC (d := fun E => d (E.map finProdFinEquiv)) hd0
        (fun q x y u v => ∑ θ, pd.A θ x y u v)) :=
    Grid.ZC_congr hd0 (P := Grid.Tnat) (P' := fun q x y u v => ∑ θ, pd.A θ x y u v) hcong
  have h2 : OVal.Eq (Grid.ZC (d := fun E => d (E.map finProdFinEquiv)) hd0
        (fun q x y u v => ∑ θ, (fun (θ : Fin pd.n) (_ : Grid.Rect g) => pd.A θ) θ q x y u v))
      (OVal.sum (Finset.univ : Finset (Grid.Rect g → Fin pd.n))
        (fun ι => Grid.ZC (d := fun E => d (E.map finProdFinEquiv)) hd0 (fun q => pd.A (ι q)))) :=
    Grid.ZC_sum hd0 (fun θ (_ : Grid.Rect g) => pd.A θ)
  have h3 : OVal.Eq (OVal.sum (Finset.univ : Finset (Grid.Rect g → Fin pd.n))
        (fun ι => Grid.ZC (d := fun E => d (E.map finProdFinEquiv)) hd0 (fun q => pd.A (ι q))))
      (Grid.ZC (d := fun E => d (E.map finProdFinEquiv)) hd0 Grid.Tnat) := by
    intro R _ env
    exact ((h1 R env).trans (h2 R env)).symm
  have hsum : OCost (OVal.sum (Finset.univ : Finset (Grid.Rect g → Fin pd.n))
        (fun ι => Grid.ZC (d := fun E => d (E.map finProdFinEquiv)) hd0 (fun q => pd.A (ι q))))
      (Finset.univ.card * (costS K e D (lamC (Wamp g lam DP) (Pamp g lam) g K ζ)
          (tC (Wamp g lam DP) (Pamp g lam) g K ζ (lineT g lam c₀)) + 1) + 1) :=
    cost_sum _ _ _ (fun ι _ => Grid.cost_ZC_iota (d := fun E => d (E.map finProdFinEquiv))
      hd0 hdle hlam pd ι K hK hKg hA hζ0 (by linarith) hG2)
  have hZ := OCost.congr hsum h3
  have hG := OCost.congr hZ (Grid.ZC_Tnat (d := fun E => d (E.map finProdFinEquiv)) hd0)
  have hZNF := cost_ZNF_of_grid g d _ hG
  have hcard : (Finset.univ : Finset (Grid.Rect g → Fin pd.n)).card
      = pd.n ^ Fintype.card (Grid.Rect g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [hcard] at hZNF
  refine OCost.mono hZNF ?_
  apply Nat.le_floor
  have hA' := hC K g lam pd.n e D ζ hK hKg hlam he0 he1 hD hζ0 hζ1 hζg hc0 pd.n_le
  refine le_trans (le_of_eq ?_) hA'
  push_cast
  ring

end RingCSP.Rcsp
