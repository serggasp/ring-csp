module

public import RingCSP.TSPA.Defs
public import RingCSP.HSM.PolyA
public import RingCSP.Cont.TMStepPolyT
public import ToTuring.Lib.Unary

@[expose] public section

namespace RingCSP.TSPA

open Groundwork RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM RingCSP.HSM

theorem P1_aS_polyT : PolyT aS := by
  have h : PolyT fun n : ℕ => max 1 ((Nat.log2 n + 1) ^ 2 / 6) := by
    have h1 : PolyT fun n : ℕ => (Nat.log2 n + 1) ^ 2 :=
      PolyT.pow_const (PolyT.add (PolyT.log2' PolyT.id') (PolyT.const 1)) 2
    exact PolyT.max' (PolyT.const 1) (PolyT.div h1 (PolyT.const 6))
  exact h.congr fun n => by simp only [aS, Nat.log2_eq_log_two]

theorem rA_polyT : PolyT rA := by
  have hs := P1_aS_polyT
  have h : PolyT fun n : ℕ => (n + aS n - 1) / aS n :=
    PolyT.div (PolyT.sub (PolyT.add PolyT.id' hs) (PolyT.const 1)) hs
  exact h.congr fun n => rfl

theorem aIdx_polyT : PolyT aIdx := by
  have hn : PolyT fun x : TC => x.1.1 := by fun_prop
  have hr : PolyT fun x : TC => rA x.1.1 := PolyT.comp (f := rA) rA_polyT hn
  have hl : PolyT fun x : TC => x.2 := by fun_prop
  have hU : Unary fun x : TC => min (rA x.1.1) x.2.length := PolyT.unary_min_length hr hl
  exact (PolyT.pow_unary (PolyT.mul hn hn) hU).congr fun x => rfl

theorem P1_hsIA_polyT : PolyT hsIA := by
  have hr : PolyT fun t : DigT => rA t.1 := PolyT.comp (f := rA) rA_polyT (by fun_prop)
  have ha : PolyT fun t : DigT => t.2.2.map fun a => (a.1, a.2.1, (a.2.2 : ℤ)) := by
    have hc : PolyT fun p : DigT × (ℕ × ℕ × ℕ) => (p.2.1, p.2.2.1, ((p.2.2.2 : ℕ) : ℤ)) := by
      have : PolyT fun p : DigT × (ℕ × ℕ × ℕ) => ((p.2.2.2 : ℕ) : ℤ) :=
        PolyT.natCast (by fun_prop)
      fun_prop
    exact PolyT.map (f := fun (_ : DigT) (a : ℕ × ℕ × ℕ) => (a.1, a.2.1, (a.2.2 : ℤ)))
      (l := fun t => t.2.2) hc (by fun_prop)
  have : PolyT fun t : DigT => (rA t.1, t.1, t.2.2.map fun a => (a.1, a.2.1, (a.2.2 : ℤ))) := by
    fun_prop
  exact this.congr fun t => rfl

theorem P1_aPrep_polyT : PolyT aPrep := by
  have h : PolyT fun p : TC × ℕ => (hsIA p.1.1, p.2) := by
    have := PolyT.comp (f := hsIA) P1_hsIA_polyT (g := fun p : TC × ℕ => p.1.1) (by fun_prop)
    fun_prop
  exact (PolyT.comp (f := hsPrep) B12_hsPrep_polyT h).congr fun p => rfl

theorem aSel_polyT : PolyT aSel := by
  have hP := P1_aPrep_polyT
  have h : PolyT fun p : TC × ℕ =>
      (aPrep p).elim (Sum.inr () : (TC × (HI × List ℕ)) ⊕ Unit)
        (fun q => (Sum.inl (p.1, q) : (TC × (HI × List ℕ)) ⊕ Unit)) :=
    PolyT.optionElim (o := aPrep) (d := fun _ => (Sum.inr () : (TC × (HI × List ℕ)) ⊕ Unit))
      (f := fun p q => (Sum.inl (p.1, q) : (TC × (HI × List ℕ)) ⊕ Unit)) hP (by fun_prop)
      (by fun_prop)
  exact h.congr fun p => by
    unfold aSel
    cases aPrep p <;> rfl

theorem P1_aSub_polyT : PolyT fun q : TC × List Bool => aSub q.1 q.2 := by
  have hf : PolyT fun q : TC × List Bool =>
      ((q.1.1.2.2.zip q.2).filter fun p => p.2).map Prod.fst := by
    have hz : PolyT fun q : TC × List Bool => q.1.1.2.2.zip q.2 := by fun_prop
    have hfl : PolyT fun q : TC × List Bool => (q.1.1.2.2.zip q.2).filter fun p => p.2 :=
      PolyT.filter (f := fun (_ : TC × List Bool) (p : (ℕ × ℕ × ℕ) × Bool) => p.2)
        (by fun_prop) hz
    exact PolyT.map (f := fun (_ : TC × List Bool) (p : (ℕ × ℕ × ℕ) × Bool) => p.1)
      (by fun_prop) hfl
  have : PolyT fun q : TC × List Bool =>
      (((q.1.1.1, q.1.1.2.1, ((q.1.1.2.2.zip q.2).filter fun p => p.2).map Prod.fst) : DigT),
        q.1.2) := by fun_prop
  exact this.congr fun q => rfl

theorem aMSel_polyT : PolyT aMSel := by
  have hS := P1_aSub_polyT
  have h : PolyT fun z : (TC × (HI × List ℕ)) × Option (List Bool) =>
      z.2.elim (Sum.inr () : TC ⊕ Unit) (fun m => (Sum.inl (aSub z.1.1 m) : TC ⊕ Unit)) :=
    PolyT.optionElim (o := fun z : (TC × (HI × List ℕ)) × Option (List Bool) => z.2)
      (d := fun _ => (Sum.inr () : TC ⊕ Unit))
      (f := fun z m => (Sum.inl (aSub z.1.1 m) : TC ⊕ Unit)) (by fun_prop) (by fun_prop)
      (by
        have := PolyT.comp (f := fun q : TC × List Bool => aSub q.1 q.2) hS
          (g := fun p : ((TC × (HI × List ℕ)) × Option (List Bool)) × List Bool => (p.1.1.1, p.2))
          (by fun_prop)
        fun_prop)
  exact h.congr fun z => by
    unfold aMSel
    cases z.2 <;> rfl

end RingCSP.TSPA
