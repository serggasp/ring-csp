module

public import RingCSP.Sparse3.CQWhile

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork QueryMachines RingCSP.Cont RingCSP.ContSp

theorem CQClose_dfs {C γ : Type} [HasSize C] [HasSize γ]
    (V : QueryMachine (List ℕ) Bool (C × (List ℕ × γ)) γ) (O : List ℕ → Option Bool) :
    (dfsVisitQ V).close O = dfsVisitM (Stepped.ofOption fun p : C × List ℕ => O p.2) (V.close O) := by
  have hBody : (dvBodyQ V).close O
      = dvBody (Stepped.ofOption fun p : C × List ℕ => O p.2) (V.close O) := by
    simp only [dvBodyQ, dvQueryQ, dvBody, dvQuery, qO, QueryMachine.close_bind,
      QueryMachine.close_mapIn, QueryMachine.close_branch, QueryMachine.close_lift,
      QueryMachine.close_query]
  unfold dfsVisitQ dfsVisitM dvLoop
  simp only [qO, QueryMachine.close_bind, QueryMachine.close_mapIn, QueryMachine.close_branch,
    QueryMachine.close_lift, QueryMachine.close_query, CQWhile_close, hBody]

theorem CQClose_cnt {C : Type} [HasSize C] (O : List ℕ → Option Bool) :
    (cntQ (C := C)).close O = cntM (Stepped.ofOption fun p : C × List ℕ => O p.2) := by
  unfold cntQ cntM
  simp only [QueryMachine.close_mapOut, QueryMachine.close_mapIn]
  rw [CQClose_dfs]
  simp only [QueryMachine.close_lift]

end RingCSP.Sparse3
