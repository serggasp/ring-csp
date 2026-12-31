module

public import RingCSP.Space4.CircDefs
public import RingCSP.Circ.IsPolyT
public import RingCSP.ContSp.EngSegPolyT

@[expose] public section

namespace RingCSP.Space4

open RingCSP.Circ RingCSP.ContSp RingCSP.Unif Groundwork

/-! ### Projections of the prepared data -/

private theorem CircSpPolyT_Ku : Unary fun p : CPrep => p.K :=
  Unary.of_length (w := fun p : CPrep => p.2.2.1) (by fun_prop)

private theorem CircSpPolyT_Du1 : Unary fun p : CPrep => p.D + 1 :=
  Unary.add (Unary.of_length (w := fun p : CPrep => p.2.2.2.1) (by fun_prop)) (Unary.const 1)

private theorem CircSpPolyT_Nu : Unary fun p : CPrep => p.N :=
  Unary.mul CircSpPolyT_Ku CircSpPolyT_Du1

/-- The modulus `2^N` is polynomial-time (its exponent is unary). -/
private theorem CircSpPolyT_mod : PolyT cMod := by
  unfold cMod
  exact PolyT.two_pow CircSpPolyT_Nu

/-- The oracle leaf is polynomial-time (`cOr_polyT`, cast to `ℤ`). -/
private theorem CircSpPolyT_lf : PolyT fun p : CPrep × UO => cLf p.1 p.2 := by
  unfold cLf
  exact PolyT.natCast cOr_polyT

theorem cirSM_isPolyT (c1 cp x0 d : ℕ) (red : List ℤ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (cirSM c1 cp x0 d red)) := by
  obtain ⟨hC⟩ := segEvalM_isPolyT c1 cp x0 hx htab cWord cWord_polyT cMod CircSpPolyT_mod
    cLf CircSpPolyT_lf
  have : IsPolyT (cirSegCore c1 cp x0) := hC
  have : IsPolyT (Stepped.ofFun (cPost d red)) := IsPolyT.ofFun (cPost_polyT d red)
  have : IsPolyT (Stepped.bind (cirSegCore c1 cp x0) (Stepped.ofFun (cPost d red))) :=
    IsPolyT.bind
  have : IsPolyT (Stepped.ofFun (id : List Bool → List Bool)) := IsPolyT.ofFun PolyT.id'
  unfold cirSM
  exact ⟨IsPolyT.branch (cSel_polyT d red)⟩

theorem cirBSM_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (cirBSM c1 cp x0)) := by
  obtain ⟨hC⟩ := cirSM_isPolyT c1 cp x0 2 [-1, 0] hx htab
  have : IsPolyT (cirSM c1 cp x0 2 [-1, 0]) := hC
  have : IsPolyT (Stepped.ofFun fun _ : List Bool × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT bPadLoop := by
    unfold bPadLoop
    exact IsPolyT.foldRange bPadLen_polyT (by fun_prop) (by fun_prop)
  have : IsPolyT bPadLoop := hPad
  have : IsPolyT (Stepped.mapIn bTransU (cirSM c1 cp x0 2 [-1, 0])) :=
    IsPolyT.mapIn bTransU_polyT
  unfold cirBSM
  exact ⟨IsPolyT.bind⟩

end RingCSP.Space4
