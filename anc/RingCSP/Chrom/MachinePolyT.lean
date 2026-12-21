module

public import RingCSP.Chrom.ChDefs
public import RingCSP.Value.MachinePolyT
public import RingCSP.Chrom.SelPolyT
public import RingCSP.Chrom.ColPolyT
public import RingCSP.Chrom.CorePolyT
public import ToTuring.Poly.Comb
public import ToTuring.Poly.Range

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

/-- **H21.** -/
theorem chM_isPolyT (c1 cp x0 : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (chM c1 cp x0)) := by
  obtain ⟨hV⟩ := vM_isPolyT c1 cp x0 htab
  have : IsPolyT (vM c1 cp x0) := hV
  obtain ⟨hL⟩ := largeM_isPolyT
  have : IsPolyT largeM := hL
  have : IsPolyT (Stepped.mapIn colWord (vM c1 cp x0)) := IsPolyT.mapIn colWord_polyT
  have hSmall : IsPolyT (smallM c1 cp x0) := by
    unfold smallM
    exact IsPolyT.mapOut (by fun_prop)
  have : IsPolyT (smallM c1 cp x0) := hSmall
  have hBody1 : IsPolyT (Stepped.branch (id : (CG × ℕ) ⊕ (CG × ℕ) → (CG × ℕ) ⊕ (CG × ℕ))
      (smallM c1 cp x0) largeM) := IsPolyT.branch PolyT.id'
  have : IsPolyT (Stepped.ofFun (id : Bool → Bool)) := IsPolyT.ofFun PolyT.id'
  have hq : PolyT fun a : CG × ℕ => q0 a.1.2.length := q0_polyT.comp (by fun_prop)
  have hSel : PolyT bodySel := by
    unfold bodySel
    refine PolyT.ite' (c := fun a : CG × ℕ => a.2 = 0) (by fun_prop) (by fun_prop) ?_
    refine PolyT.ite' (c := fun a : CG × ℕ => a.1.2.isEmpty = true) (by fun_prop) (by fun_prop) ?_
    refine PolyT.ite' (c := fun a : CG × ℕ => a.2 = 1) (by fun_prop) (by fun_prop) ?_
    exact PolyT.ite' (c := fun a : CG × ℕ => a.2 ≤ q0 a.1.2.length) (by fun_prop) (by fun_prop) (by fun_prop)
  have hBody : IsPolyT (bodyM c1 cp x0) := by
    unfold bodyM
    exact IsPolyT.branch hSel
  have : IsPolyT (bodyM c1 cp x0) := hBody
  have hFR : IsPolyT (Stepped.firstRange (fun g : CG => g.1 + 1) (bodyM c1 cp x0) id) :=
    IsPolyT.firstRange (by fun_prop) PolyT.id'
  have : IsPolyT (Stepped.firstRange (fun g : CG => g.1 + 1) (bodyM c1 cp x0) id) := hFR
  have hLoop : IsPolyT (loopM c1 cp x0) := by
    unfold loopM
    exact IsPolyT.mapOut (PolyT.comp RingCSP.Front.natWord_polyT (by fun_prop))
  have : IsPolyT (loopM c1 cp x0) := hLoop
  have : IsPolyT (Stepped.ofFun (id : List Bool → List Bool)) := IsPolyT.ofFun PolyT.id'
  unfold chM
  exact ⟨IsPolyT.branch chSel_polyT⟩

end RingCSP.Chrom
