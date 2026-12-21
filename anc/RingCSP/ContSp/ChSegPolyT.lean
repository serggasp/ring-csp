module

public import RingCSP.ContSp.VSegPolyT
public import RingCSP.Chrom.MachinePolyT

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Chrom RingCSP.Unif Groundwork

/-- **Ch-S3.** -/
theorem chSegM_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (RingCSP.ContSp.chSegM c1 cp x0)) := by
  obtain ⟨hV⟩ := vSegM_isPolyT c1 cp x0 hx htab
  have : IsPolyT (vSegM c1 cp x0) := hV
  obtain ⟨hL⟩ := largeM_isPolyT
  have : IsPolyT largeM := hL
  have : IsPolyT (Stepped.mapIn colWord (vSegM c1 cp x0)) := IsPolyT.mapIn colWord_polyT
  have hSmall : IsPolyT (smallSM c1 cp x0) := by
    unfold smallSM
    exact IsPolyT.mapOut (by fun_prop)
  have : IsPolyT (smallSM c1 cp x0) := hSmall
  have hBody1 : IsPolyT (Stepped.branch (id : (CG × ℕ) ⊕ (CG × ℕ) → (CG × ℕ) ⊕ (CG × ℕ))
      (smallSM c1 cp x0) largeM) := IsPolyT.branch PolyT.id'
  have : IsPolyT (Stepped.ofFun (id : Bool → Bool)) := IsPolyT.ofFun PolyT.id'
  have hq : PolyT fun a : CG × ℕ => q0 a.1.2.length := q0_polyT.comp (by fun_prop)
  have hSel : PolyT bodySel := by
    unfold bodySel
    refine PolyT.ite' (c := fun a : CG × ℕ => a.2 = 0) (by fun_prop) (by fun_prop) ?_
    refine PolyT.ite' (c := fun a : CG × ℕ => a.1.2.isEmpty = true) (by fun_prop) (by fun_prop) ?_
    refine PolyT.ite' (c := fun a : CG × ℕ => a.2 = 1) (by fun_prop) (by fun_prop) ?_
    exact PolyT.ite' (c := fun a : CG × ℕ => a.2 ≤ q0 a.1.2.length) (by fun_prop) (by fun_prop) (by fun_prop)
  have hBody : IsPolyT (chBodySM c1 cp x0) := by
    unfold chBodySM
    exact IsPolyT.branch hSel
  have : IsPolyT (chBodySM c1 cp x0) := hBody
  have hFR : IsPolyT (Stepped.firstRange (fun g : CG => g.1 + 1) (chBodySM c1 cp x0) id) :=
    IsPolyT.firstRange (by fun_prop) PolyT.id'
  have : IsPolyT (Stepped.firstRange (fun g : CG => g.1 + 1) (chBodySM c1 cp x0) id) := hFR
  have hLoop : IsPolyT (chLoopSM c1 cp x0) := by
    unfold chLoopSM
    exact IsPolyT.mapOut (PolyT.comp RingCSP.Front.natWord_polyT (by fun_prop))
  have : IsPolyT (chLoopSM c1 cp x0) := hLoop
  have : IsPolyT (Stepped.ofFun (id : List Bool → List Bool)) := IsPolyT.ofFun PolyT.id'
  unfold chSegM
  exact ⟨IsPolyT.branch chSel_polyT⟩

end RingCSP.ContSp
