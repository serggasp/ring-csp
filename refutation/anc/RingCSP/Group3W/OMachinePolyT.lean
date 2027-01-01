module

public import RingCSP.Group3W.OPolyT
public import RingCSP.Group3W.MachinePolyT

@[expose] public section

namespace RingCSP.Group3W

open Groundwork Groundwork.PolyT RingCSP.Front RingCSP.Main

private theorem OMachinePolyT_intWord : PolyT RingCSPSpecGroup3.intWord := by
  unfold RingCSPSpecGroup3.intWord
  exact PolyT.cons' (PolyT.decide_ltZ (by fun_prop) (PolyT.const (0 : ℤ)))
    (RingCSP.Front.natWord_polyT.comp (PolyT.natAbs (by fun_prop)))

private theorem OMachinePolyT_leafF : PolyT fun y : ONd => oLeafF y := by
  unfold oLeafF
  have h1 : PolyT fun p : ONd × (ℕ × Bool) => [p.2] :=
    cons' (by fun_prop) (const [])
  have h2 : PolyT fun y : ONd => y.2.2.map fun l => [l] :=
    map (f := fun (_ : ONd) (l : ℕ × Bool) => [l]) h1 (by fun_prop)
  exact append h2 (by fun_prop)

theorem oLeafIn_polyT (s : ℕ) : PolyT (oLeafIn s) := by
  have hl : PolyT fun y : ODn => oLeafF y.1 := OMachinePolyT_leafF.comp (by fun_prop)
  unfold oLeafIn
  exact prodMk (prodMk (prodMk (const _) (by fun_prop)) hl) (by fun_prop)

theorem oLeafP_polyT : PolyT fun y : ODn => (oLeafF y.1).any List.isEmpty := by
  have hl : PolyT fun y : ODn => oLeafF y.1 := OMachinePolyT_leafF.comp (by fun_prop)
  exact PolyT.any (f := fun _ c => List.isEmpty c) (by fun_prop) hl

theorem oFin_polyT : PolyT oFin := by
  unfold oFin liftZ
  have hM : PolyT fun p : OIn × ℕ => p.1.2.2.2 := by fun_prop
  have hr : PolyT fun p : OIn × ℕ => p.2 % p.1.2.2.2 := mod (by fun_prop) hM
  exact ite' (decide_lt (mul (const 2) hr) hM) (natCast hr) (subZ (natCast hr) (natCast hM))

theorem wdInOf_polyT : PolyT wdInOf := by
  have hW : PolyT fun w : List Bool => wInOf 0 w := wInOf_polyT 0
  unfold wdInOf
  exact prodMk hW.fst.snd (prodMk hW.fst.fst.snd hW.snd)

/-- **The machine is `IsPolyT`.** -/
theorem wdM_isPolyT (k' s : ℕ) : Nonempty (IsPolyT (wdM k' s)) := by
  obtain ⟨hL⟩ := wLeafM_isPolyT
  have : IsPolyT wLeafM := hL
  have : IsPolyT (wLeafT k') := IsPolyT.mapIn (wLeafIn_polyT k')
  have : IsPolyT (wWalk k') := CountKSat.isPolyT_walkSum (wStep_polyT k') wRoot_polyT
  have : IsPolyT (Stepped.mapIn (oLeafIn s) (wWalk k')) := IsPolyT.mapIn (oLeafIn_polyT s)
  have : IsPolyT (Stepped.const 0 : Stepped ODn ℕ) := IsPolyT.const 0
  have : IsPolyT (oLeafT k' s) := IsPolyT.ite oLeafP_polyT
  have : IsPolyT (oWalk k' s) := CountKSat.isPolyT_walkSum (oStep_polyT k') (oRoot_polyT k')
  have : IsPolyT (Stepped.ofFun oFin) := IsPolyT.ofFun oFin_polyT
  have : IsPolyT (oCount k' s) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn wdInOf (oCount k' s)) := IsPolyT.mapIn wdInOf_polyT
  exact ⟨IsPolyT.mapOut OMachinePolyT_intWord⟩

end RingCSP.Group3W
