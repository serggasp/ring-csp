module

public import RingCSP.Unif.UNExpEq
public import RingCSP.Alg.ExpBridge
public import RingCSP.Alg.SigmaChoose
public import RingCSP.Rcsp.SqrtDecomp
public import RingCSP.Rcsp.GridSplit

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

variable {R : Type} [CommRing R]

private theorem UNSigmaZ_iota_lt (tab : PTab) (g s : ℕ) (hN : 0 < tab.N) (q : Grid.Rect g) :
    iotaU tab g s (rectIdx q) < tab.N := by
  unfold iotaU groupMap
  have h := mrDigit_lt (List.replicate (nRect g) tab.N) s (rectIdx q)
    (by simp [List.getD_eq_getElem?_getD, rectIdx_lt q, hN])
  simpa [List.getD_eq_getElem?_getD, List.getElem?_replicate, rectIdx_lt q, hN] using h

private theorem UNSigmaZ_expGI_congr {g : ℕ} {d : Sym2 (Grid.Cell g) → ℕ}
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < d e)
    {o o' : Bool} {r r' : Grid.Rect g → ℕ} {Lf Lf' Rf Rf' : Grid.Rect g → ℕ → ℕ → ℕ → ℤ}
    (ho : o = o') (hr : r = r') (hl : Lf = Lf') (hR : Rf = Rf') :
    OVal.Eq (Grid.expGI hd o r Lf Rf).Z (Grid.expGI hd o' r' Lf' Rf').Z := by
  subst ho hr hl hR
  intro R _ env
  rfl

theorem ampBaseU_Z (g : ℕ) (T : List (List ℕ)) (tab : PTab) {c₀ DP : ℕ}
    (hp : PiecesProps c₀ DP tab.lam tab.N tab.Af tab.crf tab.ccf tab.frf tab.hrf tab.fcf tab.hcf)
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < gridD g (tbl T) e)
    (hdle : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → gridD g (tbl T) e ≤ 2 ^ tab.lam)
    (s : ℕ) (envF : ℕ → (ℕ → ℕ) → R) :
    (ampBaseU T tab g s envF).Z =
      Grid.ZC hd (fun q => tab.Af (iotaU tab g s (rectIdx q))) R
        (fun o => gmap (toSym2 (g * g) (tbl T)) o R (nfEnvOf (g * g) (tbl T) envF)) := by
  have hN : 0 < tab.N := hp.one_le_n
  let ι : Grid.Rect g → Fin (mkPD hp).n := fun q =>
    ⟨iotaU tab g s (rectIdx q), UNSigmaZ_iota_lt tab g s hN q⟩
  have hι : ∀ q, ((ι q : Fin (mkPD hp).n) : ℕ) = iotaU tab g s (rectIdx q) := fun q => rfl
  have hdle' : ∀ E : Sym2 (Grid.Cell g), ¬ E.IsDiag → gridD g (tbl T) E ≤ 2 ^ tab.lam :=
    hdle
  have hD := Grid.decomp_oS (d := gridD g (tbl T)) (mkPD hp) ι hdle'
  have hZ := Grid.Z_expGI hd (Grid.oS (mkPD hp) ι) (Grid.rS (gridD g (tbl T)) (mkPD hp) ι)
    (Grid.LfS (gridD g (tbl T)) (mkPD hp) ι) (Grid.RfS (gridD g (tbl T)) (mkPD hp) ι)
    (fun q => tab.Af (iotaU tab g s (rectIdx q))) hD
  unfold ampBaseU
  rw [CG_exp_Z g (tbl T) hd (oU tab g s) (rU T tab g s) (LfU T tab g s) (RfU T tab g s) envF]
  have hE : OVal.Eq (Grid.expGI hd (oU tab g s) (fun q => rU T tab g s (rectIdx q))
      (fun q => LfU T tab g s (rectIdx q)) (fun q => RfU T tab g s (rectIdx q))).Z
      (Grid.expGI hd (Grid.oS (mkPD hp) ι) (Grid.rS (gridD g (tbl T)) (mkPD hp) ι)
        (Grid.LfS (gridD g (tbl T)) (mkPD hp) ι) (Grid.RfS (gridD g (tbl T)) (mkPD hp) ι)).Z :=
    UNSigmaZ_expGI_congr hd (oU_eq tab g s hp ι hι)
      (funext fun q => rU_eq T tab g s hp ι hι q)
      (funext fun q => LfU_eq T tab g s hp ι hι q)
      (funext fun q => RfU_eq T tab g s hp ι hι q)
  exact (hE R _).trans (hZ R _)

end RingCSP.Unif
