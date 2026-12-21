module

public import RingCSP.Sparse3.HMPolyEnum
public import RingCSP.Sparse3.HMPolyRule
public import RingCSP.ContSp.WhileRuns
public import RingCSP.Sparse2.S2Basic

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork RingCSP.Sparse2 RingCSP.ContSp

theorem HMIsPoly_rule1M : Nonempty (IsPolyT rule1M) := by
  have hStart : PolyT fun a : R1In => (some (a, ([] : List ℕ)) : Option (R1In × List ℕ)) := by
    fun_prop
  have hOff : IsPolyT (Stepped.ofFun fun _ : R1In => (none : RuleOut)) :=
    IsPolyT.ofFun (by fun_prop)
  have hCand : IsPolyT (Stepped.ofFun fun p : R1In × List ℕ => candOfR p.2) :=
    IsPolyT.ofFun (by fun_prop)
  have hcs : PolyT fun p : (R1In × Option (ℕ × List ℕ)) × (R1In × List ℕ) × List ℕ =>
      csUpd p.1.1.1 p.1.1.2 p.1.2 p.2.2 :=
    HMPolyRule_csUpd.comp (g := fun p : (R1In × Option (ℕ × List ℕ)) × (R1In × List ℕ) × List ℕ =>
      ((p.1.1.1, p.1.1.2), p.1.2, p.2.2)) (by fun_prop)
  have hg : PolyT fun p : (R1In × Option (ℕ × List ℕ)) × (R1In × List ℕ) × List ℕ =>
      ((p.1.1, csUpd p.1.1.1 p.1.1.2 p.1.2 p.2.2) : R1In × Option (ℕ × List ℕ)) :=
    Groundwork.PolyT.prodMk (by fun_prop) hcs
  have hFold : IsPolyT (Stepped.foldWhile rule1Start rule1Next
      (Stepped.ofFun fun p : R1In × List ℕ => candOfR p.2)
      (fun (acc : R1In × Option (ℕ × List ℕ)) (_ : R1In × List ℕ) (l : List ℕ) =>
        (acc.1, csUpd acc.1.1 acc.1.2 acc.2 l))
      fun a => (a, none)) :=
    IsPolyT.foldWhile hStart HMPolyRule_rule1Next hg (by fun_prop)
  have hMap : IsPolyT (Stepped.mapOut (Stepped.foldWhile rule1Start rule1Next
      (Stepped.ofFun fun p : R1In × List ℕ => candOfR p.2)
      (fun (acc : R1In × Option (ℕ × List ℕ)) (_ : R1In × List ℕ) (l : List ℕ) =>
        (acc.1, csUpd acc.1.1 acc.1.2 acc.2 l))
      (fun a => (a, none))) rule1Fin) :=
    IsPolyT.mapOut HMPolyRule_rule1Fin
  unfold rule1M
  exact ⟨IsPolyT.branch HMPolyRule_rule1Sel⟩

theorem HMIsPoly_run1M : Nonempty (IsPolyT run1M) := by
  obtain ⟨hR⟩ := HMIsPoly_rule1M
  have hMR : IsPolyT (Stepped.mapIn (fun z : Run1St => (z.1, z.2.2.2)) rule1M) :=
    IsPolyT.mapIn (by fun_prop)
  have hU : IsPolyT (Stepped.ofFun run1Upd) := IsPolyT.ofFun HMPolyRule_run1Upd
  have hBody : IsPolyT run1Body := by
    unfold run1Body
    exact IsPolyT.bind
  unfold run1M
  exact whileM_isPolyT run1Body

theorem HMIsPoly_run2M : Nonempty (IsPolyT run2M) := by
  have hB : IsPolyT (Stepped.ofFun run2Body) := IsPolyT.ofFun HMPolyRule_run2Body
  unfold run2M
  exact whileM_isPolyT _

theorem HMIsPoly_enumM : Nonempty (IsPolyT enumM) := by
  obtain ⟨hR1⟩ := HMIsPoly_run1M
  obtain ⟨hR2⟩ := HMIsPoly_run2M
  have hRow1In : IsPolyT (Stepped.mapIn row1In run1M) := IsPolyT.mapIn HMPolyEnum_row1In
  have hInner : IsPolyT innerM := by
    unfold innerM
    have hRow2In : IsPolyT (Stepped.mapIn row2In run2M) := IsPolyT.mapIn HMPolyEnum_row2In
    have hRow2Fin : IsPolyT (Stepped.ofFun row2Fin) := IsPolyT.ofFun HMPolyEnum_row2Fin
    have hRow2 : IsPolyT row2M := by
      unfold row2M
      exact IsPolyT.bind
    exact IsPolyT.foldRange HMPolyEnum_innerN HMPolyEnum_pickG (by fun_prop)
  have hId : IsPolyT (Stepped.ofFun (id : PickAcc → PickAcc)) := IsPolyT.ofFun (by fun_prop)
  have hBranch : IsPolyT (Stepped.branch row1Sel innerM (Stepped.ofFun (id : PickAcc → PickAcc))) :=
    IsPolyT.branch HMPolyEnum_row1Sel
  have hRow : IsPolyT rowM := by
    unfold rowM
    exact IsPolyT.bind
  have hEnSel : IsPolyT (Stepped.ofFun fun z : EnSt => z.2.2.2) := IsPolyT.ofFun (by fun_prop)
  have hCandM : IsPolyT candM := by
    unfold candM
    exact IsPolyT.branch HMPolyEnum_enSel
  have hAdv : IsPolyT (Stepped.ofFun enAdv) := IsPolyT.ofFun HMPolyEnum_enAdv
  have hBody : IsPolyT (Stepped.bind candM (Stepped.ofFun enAdv)) := IsPolyT.bind
  unfold enumM
  exact whileM_isPolyT _

theorem HMIsPoly_hsCoreM : Nonempty (IsPolyT hsCoreM) := by
  obtain ⟨hEn⟩ := HMIsPoly_enumM
  obtain ⟨hU⟩ := S2Basic_unaryM_isPolyT HMPolyEnum_padLen
  have hIn : IsPolyT (Stepped.mapIn hsStart enumM) := IsPolyT.mapIn HMPolyEnum_hsStart
  have hOut : IsPolyT (Stepped.mapOut (Stepped.mapIn hsStart enumM) fun acc => acc.2.2) :=
    IsPolyT.mapOut (by fun_prop)
  unfold hsCoreM
  exact ⟨IsPolyT.bind⟩

theorem HMIsPoly_hsTopM : Nonempty (IsPolyT hsTopM) := by
  obtain ⟨hC⟩ := HMIsPoly_hsCoreM
  have hIn : IsPolyT (Stepped.mapIn hsDec hsCoreM) := IsPolyT.mapIn HMPolyEnum_hsDec
  unfold hsTopM
  exact ⟨IsPolyT.mapOut HMPolyEnum_out⟩

end RingCSP.Sparse3
