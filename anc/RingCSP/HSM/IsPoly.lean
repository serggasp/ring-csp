module

public import RingCSP.HSM.PolyA
public import RingCSP.HSM.PolyB
public import ToTuring.Poly.Range
public import ToTuring.Poly.Comb

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

theorem hsTopM_isPolyT : Nonempty (IsPolyT hsTopM) := by
  have hBadBody : IsPolyT (Stepped.ofFun fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ =>
      badB p.1.1 p.1.2.1 p.1.2.2 (candN p.1.1 p.2)) := IsPolyT.ofFun badB_polyT
  have hBad : IsPolyT badM := by
    unfold badM
    exact IsPolyT.foldRange (PolyT.comp (f := mC) mC_polyT (by fun_prop)) (by fun_prop)
      (by fun_prop)
  have : IsPolyT (Stepped.mapOut badM not) := IsPolyT.mapOut (by fun_prop)
  have : IsPolyT (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, p.1.2, rhoL p.1.1 p.1.2 p.2))
      (Stepped.mapOut badM not)) := IsPolyT.mapIn (by have := rhoL_polyT; fun_prop)
  have : IsPolyT (Stepped.const false : Stepped ((HI × List ℕ) × ℕ) Bool) := IsPolyT.const false
  have : IsPolyT (Stepped.ite (fun p : (HI × List ℕ) × ℕ => rtB p.1.1 p.1.2 p.2)
      (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, p.1.2, rhoL p.1.1 p.1.2 p.2))
        (Stepped.mapOut badM not))
      (Stepped.const false)) := IsPolyT.ite rtB_polyT
  have hIn : IsPolyT inFM := by
    unfold inFM
    exact IsPolyT.foldRange fact_polyT (by fun_prop) (by fun_prop)
  have : IsPolyT (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, candN p.1.1 p.2)) inFM) :=
    IsPolyT.mapIn (by have := candN_polyT; fun_prop)
  have : IsPolyT (Stepped.ite (fun p : (HI × List ℕ) × ℕ => candOK p.1.1 p.1.2 (candN p.1.1 p.2))
      (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, candN p.1.1 p.2)) inFM)
      (Stepped.const false)) := IsPolyT.ite candOK_polyT
  have hCnt : IsPolyT cntM := by
    unfold cntM
    exact IsPolyT.foldRange (PolyT.comp (f := mC) mC_polyT (by fun_prop)) (by fun_prop)
      (by fun_prop)
  have : IsPolyT (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, p.1.2 ++ [p.2])) cntM) :=
    IsPolyT.mapIn (by fun_prop)
  have hCnts : IsPolyT cntsM := by
    unfold cntsM
    exact IsPolyT.foldRange (by unfold hM; fun_prop) (by fun_prop) (by fun_prop)
  have : IsPolyT (Stepped.mapIn (fun q : (HI × List ℕ) × ℕ => q.1) cntsM) :=
    IsPolyT.mapIn (by fun_prop)
  have : IsPolyT (Stepped.ofFun finish) := IsPolyT.ofFun finish_polyT
  have : IsPolyT (Stepped.bind (Stepped.mapIn (fun q : (HI × List ℕ) × ℕ => q.1) cntsM)
      (Stepped.ofFun finish)) := IsPolyT.bind
  have hCore : IsPolyT coreM := by
    unfold coreM
    exact IsPolyT.bind
  have : IsPolyT (Stepped.const (none : Option (List Bool)) : Stepped Unit (Option (List Bool))) :=
    IsPolyT.const _
  have : IsPolyT (Stepped.branch hsSel coreM (Stepped.const (none : Option (List Bool)))) :=
    IsPolyT.branch hsSel_polyT
  have : IsPolyT (Stepped.mapIn (fun w => hsPrep (hsDec w))
      (Stepped.branch hsSel coreM (Stepped.const (none : Option (List Bool))))) :=
    IsPolyT.mapIn hsIn_polyT
  unfold hsTopM
  exact ⟨IsPolyT.mapOut entryWord_polyT⟩

end RingCSP.HSM
