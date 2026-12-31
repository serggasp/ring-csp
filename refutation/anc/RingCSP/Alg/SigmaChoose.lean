module

public import RingCSP.Alg.DecompOurs
public import RingCSP.Alg.ExpBridge
public import RingCSP.Alg.CMergeZ
public import RingCSP.Alg.NFBridge
public import RingCSP.Rcsp.GridSplit

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp

variable {R : Type} [CommRing R]

/-- The merged frame of `σ` has the partition function of the piece choice `σ`. -/
theorem twoMerge_ampBase_Z (g : ℕ) (dN : ℕ → ℕ → ℕ) (lam : ℕ)
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < gridD g dN e) (σ : ℕ → Bool)
    (envF : ℕ → (ℕ → ℕ) → R) (K : ℕ) (π : ℕ → ℕ) (hπ : ∀ a < g, π a < K) :
    (twoMerge (ampBase g dN lam σ envF) g (rowMapN g (orientN g σ)) K π).Z =
      Grid.ZC hd (Grid.pieceOf lam (fun q => σ (rectIdx q))) R
        (fun o => gmap (toSym2 (g * g) dN) o R (nfEnvOf (g * g) dN envF)) := by
  have hZ : OVal.Eq
      (Grid.expGI hd (orientN g σ) (fun q => rnkN g dN lam σ (orientN g σ) (rectIdx q))
        (fun q => LfN g dN lam σ (orientN g σ) (rectIdx q))
        (fun q => RfN g dN lam σ (orientN g σ) (rectIdx q))).Z
      (Grid.ZC hd (Grid.pieceOf lam (fun q => σ (rectIdx q)))) := by
    intro R _ env
    exact Grid.Z_expGI hd (orientN g σ) (fun q => rnkN g dN lam σ (orientN g σ) (rectIdx q))
      (fun q => LfN g dN lam σ (orientN g σ) (rectIdx q))
      (fun q => RfN g dN lam σ (orientN g σ) (rectIdx q))
      (Grid.pieceOf lam (fun q => σ (rectIdx q)))
      (decomp_ours g dN lam σ (orientN g σ)) R env
  have hB : (ampBase g dN lam σ envF).Z =
      Grid.ZC hd (Grid.pieceOf lam (fun q => σ (rectIdx q))) R
        (fun o => gmap (toSym2 (g * g) dN) o R (nfEnvOf (g * g) dN envF)) := by
    unfold ampBase
    rw [CG_exp_Z g dN hd (orientN g σ) (rnkN g dN lam σ (orientN g σ))
      (LfN g dN lam σ (orientN g σ)) (RfN g dN lam σ (orientN g σ)) envF]
    exact hZ R _
  unfold twoMerge
  rw [CG.cmerge_Z (cmerge (ampBase g dN lam σ envF) g (rowMapN g (orientN g σ)))
      K π (fun a ha => hπ a ha),
    CG.cmerge_Z (ampBase g dN lam σ envF) g (rowMapN g (orientN g σ))
      (fun a ha => rowMapN_lt g (orientN g σ) a ha), hB]

theorem ZC_piece_eq_ZNF (g : ℕ) (dN : ℕ → ℕ → ℕ) (lam : ℕ)
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < gridD g dN e) (σ : ℕ → Bool)
    (envF : ℕ → (ℕ → ℕ) → R) (K : ℕ) (π : ℕ → ℕ) (hπ : ∀ a < g, π a < K) :
    Grid.ZC hd (Grid.pieceOf lam (fun q => σ (rectIdx q))) R
        (fun o => gmap (toSym2 (g * g) dN) o R (nfEnvOf (g * g) dN envF)) =
      ZNF K (toSym2 K (twoMerge (ampBase g dN lam σ envF) g (rowMapN g (orientN g σ)) K π).d) R
        (nfEnvOf K (twoMerge (ampBase g dN lam σ envF) g (rowMapN g (orientN g σ)) K π).d
          (twoMerge (ampBase g dN lam σ envF) g (rowMapN g (orientN g σ)) K π).F) :=
  (twoMerge_ampBase_Z g dN lam hd σ envF K π hπ).symm.trans
    (ZNF_nfEnvOf (twoMerge (ampBase g dN lam σ envF) g (rowMapN g (orientN g σ)) K π)).symm

end RingCSP.Alg
