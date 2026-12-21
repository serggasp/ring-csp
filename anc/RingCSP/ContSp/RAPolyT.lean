module

public import RingCSP.ContSp.EngSegPolyT
public import RingCSP.ContSp.VCRSDefs
public import RingCSP.Front.ReducePolyT
public import RingCSP.Cont.EExtract

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSP.Cont RingCSP.Front RingCSP.Main RingCSP.Unif Groundwork

/-- The clause evaluator of `raEv`, with the clause given. -/
private def RAS4_ev (cl vals : List ℕ) : Option ℕ :=
  if cl.any (fun c => decide (vals.getD (((cl.map (· / 2)).dedup).idxOf (c / 2)) 0 = c % 2)) then
    some 0 else none

/-- The walk of the clause: the scope index of the literal code `c`, `dedup` of the variables. -/
private theorem RAS4_sc : Groundwork.PolyT fun l : List ℕ => (l.map (fun e => e / 2)).dedup := by
  fun_prop

private theorem RAS4_pos :
    Groundwork.PolyT fun p : List ℕ × ℕ => ((p.1.map (fun e => e / 2)).dedup).idxOf (p.2 / 2) := by
  have hfst : Groundwork.PolyT fun p : List ℕ × ℕ => p.1 := by fun_prop
  have hsc : Groundwork.PolyT fun p : List ℕ × ℕ => (p.1.map (fun e => e / 2)).dedup :=
    Groundwork.PolyT.comp (f := fun l : List ℕ => (l.map (fun e => e / 2)).dedup) RAS4_sc hfst
  have hb : Groundwork.PolyT fun p : List ℕ × ℕ => p.2 / 2 := by fun_prop
  exact Groundwork.PolyT.idxOf (l := fun p : List ℕ × ℕ => (p.1.map (fun e => e / 2)).dedup)
    (b := fun p => p.2 / 2) hb hsc

private theorem RAS4_get : Groundwork.PolyT fun q : List ℕ × ℕ => q.1.getD q.2 0 := by
  fun_prop

/-- Reading a list at a polynomial index, with a generic context. -/
private theorem RAS4_getD_gen {α : Type} [Enc α] {l : α → List ℕ} {n : α → ℕ}
    (hl : Groundwork.PolyT l) (hn : Groundwork.PolyT n) :
    Groundwork.PolyT fun x => (l x).getD (n x) 0 :=
  Groundwork.PolyT.getD hl hn (Groundwork.PolyT.const 0)

set_option maxHeartbeats 800000 in
/-- The clause evaluator is polynomial-time (the clause and the values are the two inputs). -/
private theorem RAS4_ev_polyT : Groundwork.PolyT fun r : List ℕ × List ℕ => RAS4_ev r.1 r.2 := by
  have hcl : Groundwork.PolyT fun p : (List ℕ × List ℕ) × ℕ => p.1.1 := by fun_prop
  have hvals : Groundwork.PolyT fun p : (List ℕ × List ℕ) × ℕ => p.1.2 := by fun_prop
  have hc2 : Groundwork.PolyT fun p : (List ℕ × List ℕ) × ℕ => p.2 / 2 := by fun_prop
  have hm2 : Groundwork.PolyT fun p : (List ℕ × List ℕ) × ℕ => p.2 % 2 := by fun_prop
  have hsc : Groundwork.PolyT fun p : (List ℕ × List ℕ) × ℕ => (p.1.1.map (fun e => e / 2)).dedup :=
    Groundwork.PolyT.comp (f := fun l : List ℕ => (l.map (fun e => e / 2)).dedup) RAS4_sc hcl
  have hpos : Groundwork.PolyT fun p : (List ℕ × List ℕ) × ℕ =>
      ((p.1.1.map (fun e => e / 2)).dedup).idxOf (p.2 / 2) :=
    Groundwork.PolyT.idxOf (l := fun p : (List ℕ × List ℕ) × ℕ => (p.1.1.map (fun e => e / 2)).dedup)
      (b := fun p => p.2 / 2) hc2 hsc
  have hget := RAS4_getD_gen hvals hpos
  have hdec : Groundwork.PolyT fun p : (List ℕ × List ℕ) × ℕ =>
      decide (p.1.2.getD (((p.1.1.map (fun e => e / 2)).dedup).idxOf (p.2 / 2)) 0 = p.2 % 2) :=
    Groundwork.PolyT.decide_eq hget hm2
  have hany : Groundwork.PolyT fun r : List ℕ × List ℕ => r.1.any fun c =>
      decide (r.2.getD (((r.1.map (fun e => e / 2)).dedup).idxOf (c / 2)) 0 = c % 2) :=
    Groundwork.PolyT.any
      (f := fun (r : List ℕ × List ℕ) (c : ℕ) =>
        decide (r.2.getD (((r.1.map (fun e => e / 2)).dedup).idxOf (c / 2)) 0 = c % 2))
      (l := fun r => r.1) hdec (by fun_prop)
  exact (Groundwork.PolyT.cond' hany (Groundwork.PolyT.const (some 0))
    (Groundwork.PolyT.const (none : Option ℕ))).congr fun r => by
    unfold RAS4_ev
    simp

/-- The clause of `splitTabs`: the piece at the header position of table `k`, read by the walk
of EExtract (the fuel `dat.length` is enough, and `min k dat.length` gives the same empty piece). -/
private theorem RAS4_cl (dat : List ℕ) (k : ℕ) :
    (splitTabs dat.length dat).getD k [] =
      (dat.drop ((EExtract_nx dat)^[min k dat.length] 0 + 1)).take
        (dat.getD ((EExtract_nx dat)^[min k dat.length] 0) 0) := by
  have h := EExtract_split dat k 0 dat.length (by simp)
  rw [List.drop_zero] at h
  rw [h]
  by_cases hk : k ≤ dat.length
  · rw [Nat.min_eq_left hk]
  · rw [Nat.min_eq_right (by omega : dat.length ≤ k)]
    have h1 : dat.length ≤ (EExtract_nx dat)^[k] 0 := by
      have := EExtract_iter_ge dat k 0
      omega
    have h2 : dat.length ≤ (EExtract_nx dat)^[dat.length] 0 := by
      have := EExtract_iter_ge dat dat.length 0
      omega
    rw [List.getD_eq_default _ _ h1, List.getD_eq_default _ _ h2]
    simp

private theorem RAS4_raEv (dat : List ℕ) (k : ℕ) (vals : List ℕ) :
    RingCSP.ContSp.raEv dat k vals = RAS4_ev
      ((dat.drop ((EExtract_nx dat)^[min k dat.length] 0 + 1)).take
        (dat.getD ((EExtract_nx dat)^[min k dat.length] 0) 0)) vals := by
  rw [← RAS4_cl dat k]
  rfl

/-- **RA-S4.** The evaluator is polynomial-time. -/
theorem raEv_polyT :
    PolyT fun q : List ℕ × ℕ × List ℕ => RingCSP.ContSp.raEv q.1 q.2.1 q.2.2 := by
  have hP : PolyT fun q : List ℕ × ℕ × List ℕ => (EExtract_nx q.1)^[min q.2.1 q.1.length] 0 :=
    EExtract_pos_polyT
  have hdat : PolyT fun q : List ℕ × ℕ × List ℕ => q.1 := by fun_prop
  have hvals : PolyT fun q : List ℕ × ℕ × List ℕ => q.2.2 := by fun_prop
  have hP1 : PolyT fun q : List ℕ × ℕ × List ℕ =>
      (EExtract_nx q.1)^[min q.2.1 q.1.length] 0 + 1 :=
    Groundwork.PolyT.comp (f := fun n => n + 1) (by fun_prop) hP
  have hdrop : PolyT fun q : List ℕ × ℕ × List ℕ =>
      q.1.drop ((EExtract_nx q.1)^[min q.2.1 q.1.length] 0 + 1) :=
    Groundwork.PolyT.drop hP1 hdat
  have hget : PolyT fun q : List ℕ × ℕ × List ℕ =>
      q.1.getD ((EExtract_nx q.1)^[min q.2.1 q.1.length] 0) 0 :=
    Groundwork.PolyT.getD hdat hP (Groundwork.PolyT.const 0)
  have hcl : PolyT fun q : List ℕ × ℕ × List ℕ =>
      (q.1.drop ((EExtract_nx q.1)^[min q.2.1 q.1.length] 0 + 1)).take
        (q.1.getD ((EExtract_nx q.1)^[min q.2.1 q.1.length] 0) 0) :=
    Groundwork.PolyT.take hget hdrop
  have hev := Groundwork.PolyT.comp (f := fun r : List ℕ × List ℕ => RAS4_ev r.1 r.2)
    RAS4_ev_polyT (Groundwork.PolyT.prodMk hcl hvals)
  exact hev.congr fun q => (RAS4_raEv q.1 q.2.1 q.2.2).symm

/-- `raB` is polynomial-time. -/
private theorem RAS4_raB_polyT : PolyT fun t : List Unit × RCNF => RingCSP.ContSp.raB t := by
  unfold RingCSP.ContSp.raB RingCSP.ContSp.raDat RingCSP.ContSp.raScope RingCSP.ContSp.litCode
  fun_prop

/-- The selector of `raSM` is polynomial-time. -/
private theorem RAS4_raSel_polyT : PolyT RingCSP.ContSp.raSel := by
  have hB := RAS4_raB_polyT
  have hf : PolyT fun p : List Bool × (Bool × List Unit × RCNF) =>
      (if p.2.1 then (Sum.inl (RingCSPSpec.natWord 0) : List Bool ⊕ BCsp)
        else Sum.inr (RingCSP.ContSp.raB p.2.2)) := by
    have hc : PolyT fun p : List Bool × (Bool × List Unit × RCNF) => p.2.1 := by fun_prop
    have h1 : PolyT fun p : List Bool × (Bool × List Unit × RCNF) =>
        (Sum.inl (RingCSPSpec.natWord 0) : List Bool ⊕ BCsp) :=
      Groundwork.PolyT.const _
    have h2 : PolyT fun p : List Bool × (Bool × List Unit × RCNF) =>
        (Sum.inr (RingCSP.ContSp.raB p.2.2) : List Bool ⊕ BCsp) :=
      Groundwork.PolyT.inr' (Groundwork.PolyT.comp hB (by fun_prop))
    exact (Groundwork.PolyT.cond' hc h1 h2).congr fun p => by
      obtain ⟨w, b, t⟩ := p
      cases b <;> rfl
  have h := Groundwork.PolyT.optionElim (o := frontW)
    (d := fun _ : List Bool => (Sum.inl [] : List Bool ⊕ BCsp))
    (f := fun (_ : List Bool) (t : Bool × List Unit × RCNF) =>
      (if t.1 then (Sum.inl (RingCSPSpec.natWord 0) : List Bool ⊕ BCsp)
        else Sum.inr (RingCSP.ContSp.raB t.2)))
    frontW_polyT (Groundwork.PolyT.const (Sum.inl [] : List Bool ⊕ BCsp)) hf
  refine h.congr fun w => ?_
  unfold RingCSP.ContSp.raSel
  cases frontW w <;> rfl

/-- The output map `natWord ∘ headD` is polynomial-time. -/
private theorem RAS4_out_polyT : PolyT fun l : List ℕ => RingCSPSpec.natWord (l.headD 0) := by
  have h0 : PolyT fun l : List ℕ => l.getD 0 0 :=
    Groundwork.PolyT.getD (by fun_prop) (Groundwork.PolyT.const 0) (Groundwork.PolyT.const 0)
  have hnat : PolyT fun N : ℕ => RingCSPSpec.natWord N :=
    Groundwork.PolyT.bits (Groundwork.PolyT.id' (α := ℕ))
  exact (Groundwork.PolyT.comp hnat h0).congr fun l => by
    cases l <;> rfl

/-- **RA-S4.** -/
theorem raSM_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (RingCSP.ContSp.raSM c1 cp x0)) := by
  obtain ⟨hE⟩ := engSegM_isPolyT c1 cp x0 hx htab RingCSP.ContSp.raEv raEv_polyT
  have : IsPolyT (engSegM c1 cp x0 RingCSP.ContSp.raEv) := hE
  have hO : IsPolyT (Stepped.mapOut (engSegM c1 cp x0 RingCSP.ContSp.raEv)
      fun l : List ℕ => RingCSPSpec.natWord (l.headD 0)) := IsPolyT.mapOut RAS4_out_polyT
  have hId : IsPolyT (Stepped.ofFun (id : List Bool → List Bool)) := IsPolyT.ofFun PolyT.id'
  unfold RingCSP.ContSp.raSM
  exact ⟨IsPolyT.branch RAS4_raSel_polyT⟩

end RingCSP.ContSp
