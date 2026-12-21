module

public import RingCSP.Costs.CostDefs

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

private theorem NatsLen_encNat_pos (k : ℕ) : 1 ≤ (encNat k).length := by
  unfold encNat
  simp

private theorem NatsLen_encNats_ge (l : List ℕ) : l.length ≤ (encNats l).length := by
  unfold encNats
  rw [List.length_flatMap]
  calc l.length = (l.map fun _ => 1).sum := by simp
    _ ≤ (l.map fun x => (encNat x).length).sum := by
        apply List.sum_le_sum
        intro x _
        exact NatsLen_encNat_pos x

theorem nats_length_ge (I : PInst) : I.n + I.W + I.C.length ≤ (encNats I.nats).length := by
  refine le_trans ?_ (NatsLen_encNats_ge I.nats)
  unfold PInst.nats
  have hCl : I.C.length ≤ (((I.C.map fun c => c.scope.length :: c.scope ++
      (c.table.map fun p => p.length ::
        (p.map fun tm => tm.1 ++ [if tm.2 < 0 then 1 else 0, tm.2.natAbs]).flatten).flatten)).flatten).length := by
    rw [List.length_flatten, List.map_map]
    calc I.C.length = (I.C.map fun _ => 1).sum := by simp
      _ ≤ _ := by
        apply List.sum_le_sum
        intro c _
        simp
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

end RingCSP.Costs
