module

public import RingCSP.Group3W.LeafInPolyT
public import RingCSP.Group3W.WPolyT
public import RingCSP.Group3.MachinePolyT

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSP.Front RingCSP.Main

private theorem MachinePolyT_intWord : PolyT RingCSPSpecGroup3.intWord := by
  unfold RingCSPSpecGroup3.intWord
  exact PolyT.cons' (PolyT.decide_ltZ (by fun_prop) (PolyT.const (0 : ℤ)))
    (RingCSP.Front.natWord_polyT.comp (PolyT.natAbs (by fun_prop)))

theorem wSel_polyT (s : ℕ) : PolyT (wSel s) := by
  have hPW : PolyT fun w : List Bool => parseW (RingCSP.Group3.decNats w) :=
    PolyT.comp parseW_polyT RingCSP.Group3.decNats_polyT
  have hcl : PolyT fun w : List Bool => (parseW (RingCSP.Group3.decNats w)).2.1 :=
    PolyT.fst (PolyT.snd hPW)
  have hA : PolyT fun w : List Bool => (parseW (RingCSP.Group3.decNats w)).2.1.any List.isEmpty :=
    PolyT.any (f := fun _ c => List.isEmpty c) (by fun_prop) hcl
  have hw : PolyT fun w : List Bool => wInOf s w := wInOf_polyT s
  unfold wSel
  exact PolyT.cond' hA (PolyT.inl' (PolyT.const 0)) (PolyT.inr' hw)

/-- **The machine is `IsPolyT`.** -/
theorem wM_isPolyT (k s : ℕ) : Nonempty (IsPolyT (wM k s)) := by
  obtain ⟨hL⟩ := wLeafM_isPolyT
  have : IsPolyT wLeafM := hL
  have : IsPolyT (wLeafT k) := IsPolyT.mapIn (wLeafIn_polyT k)
  have : IsPolyT (wWalk k) := CountKSat.isPolyT_walkSum (wStep_polyT k) wRoot_polyT
  have : IsPolyT (Stepped.ofFun wFin) := IsPolyT.ofFun wFin_polyT
  have : IsPolyT (wCount k) := IsPolyT.bind
  have : IsPolyT (Stepped.ofFun (id : ℤ → ℤ)) := IsPolyT.ofFun PolyT.id'
  have : IsPolyT (Stepped.branch (wSel s) (Stepped.ofFun (id : ℤ → ℤ)) (wCount k)) :=
    IsPolyT.branch (wSel_polyT s)
  exact ⟨IsPolyT.mapOut MachinePolyT_intWord⟩

end RingCSP.Group3W
