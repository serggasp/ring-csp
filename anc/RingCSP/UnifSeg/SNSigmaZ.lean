module

public import RingCSP.UnifSeg.SegGrid
public import RingCSP.Unif.UNSigmaZ

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

variable {R : Type} [CommRing R]

private theorem SNSigmaZ_iota_lt (st : STab) (g s : ℕ) (hN : 0 < st.NC) (q : Grid.Rect g) :
    iotaS st g s (rectIdx q) < st.NC := by
  unfold iotaS groupMap
  have h := mrDigit_lt (List.replicate (nRect g) st.NC) s (rectIdx q)
    (by simp [List.getD_eq_getElem?_getD, rectIdx_lt q, hN])
  simpa [List.getD_eq_getElem?_getD, List.getElem?_replicate, rectIdx_lt q, hN] using h

private theorem SNSigmaZ_expGI_congr {g : ℕ} {d : Sym2 (Grid.Cell g) → ℕ}
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < d e)
    {o o' : Bool} {r r' : Grid.Rect g → ℕ} {Lf Lf' Rf Rf' : Grid.Rect g → ℕ → ℕ → ℕ → ℤ}
    (ho : o = o') (hr : r = r') (hl : Lf = Lf') (hR : Rf = Rf') :
    OVal.Eq (Grid.expGI hd o r Lf Rf).Z (Grid.expGI hd o' r' Lf' Rf').Z := by
  subst ho hr hl hR
  intro R _ env
  rfl

/-- **N04.** -/
theorem ampBaseS_Z (g : ℕ) (T : List (List ℕ)) (st : STab) {c₀ DP : ℕ}
    (hp : PiecesProps c₀ DP st.lam st.NC st.AC st.crC st.ccC st.FrC st.HrC st.FcC st.HcC)
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < gridD g (tbl T) e)
    (hdle : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → gridD g (tbl T) e ≤ 2 ^ st.lam)
    (s : ℕ) (envF : ℕ → (ℕ → ℕ) → R) :
    (ampBaseS T st g s envF).Z =
      Grid.ZC hd (fun q => st.AC (iotaS st g s (rectIdx q))) R
        (fun o => gmap (toSym2 (g * g) (tbl T)) o R (nfEnvOf (g * g) (tbl T) envF)) := by
  have hN : 0 < st.NC := hp.one_le_n
  let ι : Grid.Rect g → Fin (mkPD hp).n := fun q =>
    ⟨iotaS st g s (rectIdx q), SNSigmaZ_iota_lt st g s hN q⟩
  have hι : ∀ q, ((ι q : Fin (mkPD hp).n) : ℕ) = iotaS st g s (rectIdx q) := fun q => rfl
  have hdle' : ∀ E : Sym2 (Grid.Cell g), ¬ E.IsDiag → gridD g (tbl T) E ≤ 2 ^ st.lam :=
    hdle
  have hD := Grid.decomp_oS (d := gridD g (tbl T)) (mkPD hp) ι hdle'
  have hZ := Grid.Z_expGI hd (Grid.oS (mkPD hp) ι) (Grid.rS (gridD g (tbl T)) (mkPD hp) ι)
    (Grid.LfS (gridD g (tbl T)) (mkPD hp) ι) (Grid.RfS (gridD g (tbl T)) (mkPD hp) ι)
    (fun q => st.AC (iotaS st g s (rectIdx q))) hD
  unfold ampBaseS
  rw [CG_exp_Z g (tbl T) hd (oS' st g s) (rS' T st g s) (LfS' T st g s) (RfS' T st g s) envF]
  have hE : OVal.Eq (Grid.expGI hd (oS' st g s) (fun q => rS' T st g s (rectIdx q))
      (fun q => LfS' T st g s (rectIdx q)) (fun q => RfS' T st g s (rectIdx q))).Z
      (Grid.expGI hd (Grid.oS (mkPD hp) ι) (Grid.rS (gridD g (tbl T)) (mkPD hp) ι)
        (Grid.LfS (gridD g (tbl T)) (mkPD hp) ι) (Grid.RfS (gridD g (tbl T)) (mkPD hp) ι)).Z :=
    SNSigmaZ_expGI_congr hd (oS'_eq st g s hp ι hι)
      (funext fun q => rS'_eq T st g s hp ι hι q)
      (funext fun q => LfS'_eq T st g s hp ι hι q)
      (funext fun q => RfS'_eq T st g s hp ι hι q)
  exact (hE R _).trans (hZ R _)

end RingCSP.UnifSeg
