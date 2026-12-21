module

public import RingCSP.Group3.Decode
public import RingCSP.Group3.ParsePolyT
public import RingCSP.Group3.TranslPolyT
public import RingCSP.Main.MainPolyT
public import RingCSP.Front.OutPolyT

@[expose] public section

namespace RingCSP.Group3

open Groundwork RingCSP.Front RingCSP.Main

/-- **Group3-08.** The selector is polynomial-time. -/
theorem g3Sel_polyT (b r s : ℕ) : PolyT (g3Sel b r s) := by
  have hPC : PolyT fun w : List Bool => parseCT (decNats w) :=
    PolyT.comp parseCT_polyT decNats_polyT
  have hIn : PolyT fun w : List Bool => transl b r (parseCT (decNats w)) :=
    PolyT.comp (transl_polyT b r) hPC
  have hcl : PolyT fun w : List Bool => (g3In b r w).2 := PolyT.snd hIn
  have hA : PolyT fun w : List Bool => (g3In b r w).2.any List.isEmpty :=
    PolyT.any (f := fun _ (c : List (ℕ × Bool)) => c.isEmpty) (by fun_prop) hcl
  have hdom : PolyT fun w : List Bool => (parseCT (decNats w)).2.1 :=
    PolyT.fst (PolyT.snd hPC)
  have hlen : Unary fun w : List Bool => (g3In b r w).1 :=
    Unary.mul (Unary.const b) (Unary.of_length hdom)
  have hrep : PolyT fun w : List Bool => List.replicate (g3In b r w).1 () := hlen
  have hτ : PolyT fun _ : List Bool => PaddedDescent.tauOf s := PolyT.const _
  have hSp : PolyT fun w : List Bool => spIn s (g3In b r w).1 (g3In b r w).2 :=
    PolyT.prodMk (PolyT.prodMk hτ hrep) hcl
  unfold g3Sel
  exact PolyT.cond' hA (PolyT.inl' (PolyT.const 0)) (PolyT.inr' hSp)

/-- **Group3-08.** The machine is polynomial-time per step. -/
theorem g3M_isPolyT (b r s : ℕ) : Nonempty (IsPolyT (g3M b r s)) := by
  obtain ⟨hL⟩ := RingCSP.Main.leafT_isPolyT
  have : IsPolyT (walkT (b * r)) :=
    CountKSat.isPolyT_walkSum (spStep_polyT (b * r)) spRoot_polyT
  have : IsPolyT (Stepped.ofFun (id : ℕ → ℕ)) := IsPolyT.ofFun PolyT.id'
  have : IsPolyT (Stepped.branch (g3Sel b r s) (Stepped.ofFun (id : ℕ → ℕ)) (walkT (b * r))) :=
    IsPolyT.branch (g3Sel_polyT b r s)
  exact ⟨IsPolyT.mapOut RingCSP.Front.natWord_polyT⟩

end RingCSP.Group3
