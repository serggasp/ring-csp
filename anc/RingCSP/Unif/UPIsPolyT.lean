module

public import RingCSP.Unif.UPEmPolyT
public import RingCSP.Unif.UPNodePolyT
public import RingCSP.Unif.UPChildPolyT
public import RingCSP.Unif.UPTopPolyT
public import ToTuring.Poly.Basic

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg Groundwork

/-- **P13.** -/
theorem UM_isPolyT (c1 cp x0 : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (UM c1 cp x0)) := by
  have hneg : PolyT fun i : ℕ => onats (.neg i) :=
    PolyT.congr (f := fun i : ℕ => [2, i]) (by fun_prop) (fun i => rfl)
  have hadd : PolyT fun p : ℕ × ℕ => onats (.add p.1 p.2) :=
    PolyT.congr (f := fun p : ℕ × ℕ => [3, p.1, p.2]) (by fun_prop) (fun p => rfl)
  have hmul : PolyT fun p : ℕ × ℕ => onats (.mul p.1 p.2) :=
    PolyT.congr (f := fun p : ℕ × ℕ => [4, p.1, p.2]) (by fun_prop) (fun p => rfl)
  obtain ⟨hE⟩ := emitM_isPolyT (uTree c1) (needU cp) onats
    (polyT_kindU c1) (polyT_arityU c1) (polyT_childU c1 cp htab) (polyT_cvalU c1)
    (polyT_evU c1) (polyT_scoreU c1) (polyT_needU cp) hneg hadd hmul
  have := hE
  exact ⟨by unfold UM; exact IsPolyT.mapIn (polyT_top x0)⟩

end RingCSP.Unif
