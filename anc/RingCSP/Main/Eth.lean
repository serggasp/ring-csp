module

public import RingCSP.Main.ToTM
public import RingCSP.Main.ConstArith
public import RingCSP.Front.OutPolyT

@[expose] public section

namespace RingCSP.Main

open Algolean.Problems.SAT

/-- **K06.** A formula has a satisfying assignment of its variables iff it is satisfiable. -/
theorem countSat_ne_zero_iff (F : RingCSPSpec.Formula) :
    RingCSPSpec.countSat F ≠ 0 ↔ F ∈ CNF.satisfiable := by
  unfold RingCSPSpec.countSat
  rw [← Nat.pos_iff_ne_zero, Fintype.card_pos_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨_, hφ⟩
  · rintro ⟨a, ha⟩
    refine ⟨⟨fun v => a v.1, ?_⟩⟩
    have hagree : F.eval (fun v => if h : v ∈ RingCSPSpec.vars F then (fun v : RingCSPSpec.vars F => a v.1) ⟨v, h⟩ else false)
        = F.eval a := by
      apply CNF.eval_eq_of_agree
      intro lit hlit
      have hmem : lit.name ∈ RingCSPSpec.vars F := by
        unfold RingCSPSpec.vars
        rw [List.mem_toFinset, List.mem_flatMap]
        obtain ⟨cl, hcl, hl⟩ := List.mem_flatten.mp hlit
        exact ⟨cl, hcl, List.mem_map.mpr ⟨lit, hl, rfl⟩⟩
      rw [dif_pos hmem]
    exact hagree.trans ha

/-- **K06.** -/
theorem ethFalse : RingCSPSpec.EthFalse := by
  intro δ hδ
  obtain ⟨s₀, hs₀, hT⟩ := const_time 3 (by norm_num) δ hδ
  obtain ⟨Γ, i1, i2, i3, i4, M, outΓ, C, D, -, hM⟩ :=
    mainM_singleTape 3 (by norm_num) (fun _ => s₀) (Groundwork.Unary.const s₀) (fun _ => hs₀)
      RingCSP.Front.ethOut RingCSP.Front.ethOut_polyT
  obtain ⟨c, d, hcd⟩ := hT C D
  refine ⟨Γ, i1, i2, i3, i4, M, [], c, d, fun F hF =>
    ⟨(RingCSP.Front.ethOut (RingCSPSpec.countSat F)).map outΓ,
      Relation.RelatesWithinSteps.mono (hcd Γ F hF) (hM F hF), ?_⟩⟩
  rw [List.map_eq_nil_iff, RingCSP.Front.ethOut_eq_nil_iff, countSat_ne_zero_iff]

end RingCSP.Main
