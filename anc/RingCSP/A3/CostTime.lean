module

public import RingCSP.A3.A3Defs
public import RingCSP.Prog.Translate

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Prog

private theorem c1_cost_sum_le {Q : Type} (cm co t : ℕ) (hc : cm ≤ t) (ho : co ≤ t) :
    ∀ L : List (OInstr Q), (L.map (iCost cm co)).sum ≤ t * L.length
  | [] => by simp
  | ins :: L => by
    have h1 : iCost cm co ins ≤ t := by
      cases ins <;> simp only [iCost] <;> omega
    have h2 := c1_cost_sum_le cm co t hc ho L
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc iCost cm co ins + (L.map (iCost cm co)).sum ≤ t + t * L.length :=
          Nat.add_le_add h1 h2
      _ = t * (L.length + 1) := by ring

theorem rem_cost_time : RemCostTime := by
  unfold RemCostTime
  intro Q R _ h cm co t hc ho P
  rw [toProg_time]
  exact c1_cost_sum_le cm co t hc ho P

end RingCSP.A3
