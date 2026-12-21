module

public import RingCSP.Circ.ParsePolyT
public import RingCSP.Circ.ExecPolyT
public import RingCSP.Circ.PostPolyT
public import RingCSP.Value.MachinePolyT
public import ToTuring.Poly.Range

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork
theorem cirM_isPolyT (c1 cp x0 d : ℕ) (red : List ℤ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (cirM c1 cp x0 d red)) := by
  obtain ⟨hU⟩ := UM_isPolyT c1 cp x0 htab
  have : IsPolyT (UM c1 cp x0) := hU
  obtain ⟨hS⟩ := slpCM_isPolyT
  have : IsPolyT slpCM := hS
  have : IsPolyT (Stepped.mapIn cWord (UM c1 cp x0)) := IsPolyT.mapIn cWord_polyT
  have : IsPolyT (Stepped.bind (Stepped.mapIn cWord (UM c1 cp x0)) slpCM) := IsPolyT.bind
  have : IsPolyT (Stepped.ofFun (cPost d red)) := IsPolyT.ofFun (cPost_polyT d red)
  have : IsPolyT (Stepped.bind (Stepped.bind (Stepped.mapIn cWord (UM c1 cp x0)) slpCM)
      (Stepped.ofFun (cPost d red))) := IsPolyT.bind
  have : IsPolyT (Stepped.ofFun (id : List Bool → List Bool)) := IsPolyT.ofFun PolyT.id'
  unfold cirM
  exact ⟨IsPolyT.branch (cSel_polyT d red)⟩

theorem cirBM_isPolyT (c1 cp x0 : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (cirBM c1 cp x0)) := by
  obtain ⟨hC⟩ := cirM_isPolyT c1 cp x0 2 [-1, 0] htab
  have : IsPolyT (cirM c1 cp x0 2 [-1, 0]) := hC
  have : IsPolyT (Stepped.ofFun fun _ : List Bool × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  have hPad : IsPolyT bPadLoop := by
    unfold bPadLoop
    exact IsPolyT.foldRange bPadLen_polyT (by fun_prop) (by fun_prop)
  have : IsPolyT bPadLoop := hPad
  have : IsPolyT (Stepped.mapIn bTransU (cirM c1 cp x0 2 [-1, 0])) := IsPolyT.mapIn bTransU_polyT
  unfold cirBM
  exact ⟨IsPolyT.bind⟩

end RingCSP.Circ
