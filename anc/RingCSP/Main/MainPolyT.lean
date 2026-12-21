module

public import RingCSP.Main.MainDefs
public import RingCSP.Front.ReducePolyT
public import RingCSP.Alg.LeafMachine
public import CountKSat.Walk
public import CountKSat.Poly
public import CountKSatRate.Cert
public import UniformInK.Cert.Walk
public import ToTuring.Poly.Comb

@[expose] public section

namespace RingCSP.Main

open Groundwork RingCSP.Front

/-- **K04a.** -/
theorem spStep_polyT (k : ℕ) : PolyT (spStep k) := by
  have h := UniformInK.CertWalk.polyT_stepCU (α := SNode) (k := fun _ => k)
    (τ := fun y => y.1.1) (s := fun y => y.2) (Unary.const k) (Unary.const (2 ^ k))
    PolyT.id'.fst.fst PolyT.id'.snd
  exact PolyT.optionMap (f := fun (y : SNode) (lh : CountKSat.CNode × CountKSat.CNode) => ((y.1, lh.1), (y.1, lh.2)))
    (by fun_prop) h

/-- **K04a.** -/
theorem spRoot_polyT : PolyT spRoot := by
  have h : PolyT fun p : SIn => (p.1.2, p.2) := by fun_prop
  exact PolyT.prodMk PolyT.id'.fst (PolyT.comp CountKSat.Poly.rootC_polyT h)

/-- **K04a.** -/
theorem leafIn_polyT : PolyT leafIn := by
  have hG : PolyT leafG :=
    (PolyT.comp CountKSatRate.Cert.leafM_polyT (PolyT.id' (α := SNode)).snd).congr fun _ => rfl
  have hocc : PolyT fun y : SNode => (leafG y).occ := PolyT.comp rcnf_occ_polyT hG
  have hC : PolyT leafC := (PolyT.comp compress_polyT hG).congr fun _ => rfl
  have hp : PolyT fun y : SNode => 2 ^ ((leafG y).occ.length + 1) :=
    PolyT.two_pow (Unary.add (Unary.of_length hocc) (Unary.const 1))
  exact PolyT.prodMk hp hC

/-- **K04a.** -/
theorem leafOut_polyT : PolyT leafOut := by
  have hG : PolyT fun p : SNode × ℕ => leafG p.1 :=
    (PolyT.comp CountKSatRate.Cert.leafM_polyT (PolyT.id' (α := SNode × ℕ)).fst.snd).congr fun _ => rfl
  have hocc : PolyT fun p : SNode × ℕ => (leafG p.1).occ := PolyT.comp rcnf_occ_polyT hG
  have hn : PolyT fun p : SNode × ℕ => p.1.1.2 := PolyT.id'.fst.fst.snd
  have hsub : PolyT fun p : SNode × ℕ => p.1.1.2.length - (leafG p.1).occ.length :=
    PolyT.sub (PolyT.length hn) (PolyT.length hocc)
  have hu : Unary fun p : SNode × ℕ => p.1.1.2.length - (leafG p.1).occ.length :=
    Unary.of_le (Unary.of_length hn) hsub fun _ => Nat.sub_le _ _
  exact PolyT.mul (PolyT.two_pow hu) PolyT.id'.snd

/-- **K04a.** -/
theorem preSel_polyT (sch : ℕ → ℕ) (hsch : Unary sch) : PolyT (preSel sch) := by
  have hl : PolyT fun p : List Bool × (Bool × List Unit × RCNF) => p.2.2.1 := PolyT.id'.snd.snd.fst
  have hτ : PolyT fun p : List Bool × (Bool × List Unit × RCNF) =>
      PaddedDescent.tauOf (sch p.2.2.1.length) := by
    unfold PaddedDescent.tauOf
    exact PolyT.two_pow (Unary.add (Unary.mul (Unary.const 4)
      (Unary.comp hsch (PolyT.length hl))) (Unary.const 17))
  have hf : PolyT fun p : List Bool × (Bool × List Unit × RCNF) =>
      (bif p.2.1 then (.inl 0 : ℕ ⊕ SIn) else
        .inr ((PaddedDescent.tauOf (sch p.2.2.1.length), p.2.2.1), p.2.2.2)) :=
    PolyT.cond' PolyT.id'.snd.fst (PolyT.inl' (PolyT.const 0))
      (PolyT.inr' (PolyT.prodMk (PolyT.prodMk hτ hl) PolyT.id'.snd.snd.snd))
  exact PolyT.optionElim (o := frontW) (d := fun _ => (.inl 0 : ℕ ⊕ SIn))
    (f := fun _ t => bif t.1 then (.inl 0 : ℕ ⊕ SIn) else
      .inr ((PaddedDescent.tauOf (sch t.2.1.length), t.2.1), t.2.2))
    frontW_polyT (PolyT.inl' (PolyT.const 0)) hf

/-- **K04a.** -/
theorem leafT_isPolyT : Nonempty (IsPolyT leafT) := by
  obtain ⟨h⟩ := RingCSP.Alg.leafM_isPolyT
  have := h
  have : IsPolyT (Stepped.mapIn leafIn RingCSP.Alg.leafM) := IsPolyT.mapIn leafIn_polyT
  have : IsPolyT (Stepped.ofFun leafOut) := IsPolyT.ofFun leafOut_polyT
  exact ⟨IsPolyT.bind⟩

/-- **K04a. The machine is polynomial-time per step.** -/
theorem mainM_isPolyT (k : ℕ) (sch : ℕ → ℕ) (hsch : Unary sch) (outF : ℕ → List Bool)
    (hout : PolyT outF) : Nonempty (IsPolyT (mainM k sch outF)) := by
  obtain ⟨h⟩ := leafT_isPolyT
  have := h
  have : IsPolyT (walkT k) := CountKSat.isPolyT_walkSum (spStep_polyT k) spRoot_polyT
  have : IsPolyT (Stepped.ofFun (id : ℕ → ℕ)) := IsPolyT.ofFun PolyT.id'
  have : IsPolyT (countM k sch) := IsPolyT.branch (preSel_polyT sch hsch)
  exact ⟨IsPolyT.mapOut hout⟩

end RingCSP.Main
