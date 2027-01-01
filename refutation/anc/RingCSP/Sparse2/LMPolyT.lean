module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.LPolyT
public import RingCSP.Sparse2.S2Basic
public import RingCSP.OS.PolyNorm
public import RingCSP.WFree.Prime

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree
open Groundwork.PolyT

/-- `Nat.clog 2 m` is the bit length of `m - 1`. -/
theorem LMPolyT_clog_eq (m : ℕ) : Nat.clog 2 m = (Nat.bits (m - 1)).length := by
  rw [Nat.size_eq_bits_len]
  have key : ∀ y, Nat.clog 2 m ≤ y ↔ Nat.size (m - 1) ≤ y := fun y => by
    rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.size_le]
    have := Nat.one_le_two_pow (n := y)
    omega
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

@[fun_prop] theorem LMPolyT_clog : PolyT fun m : ℕ => Nat.clog 2 m := by
  have h : PolyT fun m : ℕ => (Nat.bits (m - 1)).length := by fun_prop
  exact h.congr fun m => (LMPolyT_clog_eq m).symm

theorem LMPolyT_irrM : Nonempty (IsPolyT irrM) := by
  have hd : PolyT fun p : (List Unit × List Bool) × ℕ => divides (divIdx p.2) p.1.2 :=
    PolyT.comp (g := fun p : (List Unit × List Bool) × ℕ => (divIdx p.2, p.1.2)) LPolyT_divides
      (prodMk (f := fun p : (List Unit × List Bool) × ℕ => divIdx p.2) (g := fun p : (List Unit × List Bool) × ℕ => p.1.2)
        (LPolyT_divIdx.comp (snd id')) (snd (fst id')))
  have hM : IsPolyT (Stepped.ofFun fun p : (List Unit × List Bool) × ℕ => !divides (divIdx p.2) p.1.2) :=
    IsPolyT.ofFun (by fun_prop)
  have hN : PolyT fun x : List Unit × List Bool => pow2P x.1 (x.2.length / 2 + 1) - 2 := by
    fun_prop
  unfold irrM
  exact ⟨IsPolyT.foldRange hN (by fun_prop) (by fun_prop)⟩

theorem LMPolyT_fieldM : Nonempty (IsPolyT fieldM) := by
  obtain ⟨hI⟩ := LMPolyT_irrM
  have hf : PolyT fun p : (List Unit × ℕ) × ℕ => (p.1.1, candP p.1.1 p.1.2 p.2) := by
    fun_prop
  have hM : IsPolyT (Stepped.mapIn (fun p : (List Unit × ℕ) × ℕ => (p.1.1, candP p.1.1 p.1.2 p.2)) irrM) :=
    IsPolyT.mapIn hf
  have hfu : PolyT fun p : Option ℕ × ℕ × Bool => firstUpd p.1 p.2.1 p.2.2 := by
    have h1 : PolyT fun p : Option ℕ × ℕ × Bool =>
        (p.1).elim (if p.2.2 then some p.2.1 else none) (fun s => some s) :=
      optionElim (o := fun p : Option ℕ × ℕ × Bool => p.1)
        (d := fun p : Option ℕ × ℕ × Bool => if p.2.2 then some p.2.1 else none)
        (f := fun _ (s : ℕ) => some s) (by fun_prop) (by fun_prop) (by fun_prop)
    refine h1.congr fun p => ?_
    rcases p with ⟨_ | s, t, b⟩ <;> rfl
  have hF : IsPolyT (Stepped.foldRange (fun x : List Unit × ℕ => pow2P x.1 x.2)
      (Stepped.mapIn (fun p : (List Unit × ℕ) × ℕ => (p.1.1, candP p.1.1 p.1.2 p.2)) irrM)
      firstUpd (fun _ => none)) :=
    IsPolyT.foldRange (by fun_prop) hfu (by fun_prop)
  have hN : IsPolyT (Stepped.ofFun fun q : (List Unit × ℕ) × Option ℕ => candP q.1.1 q.1.2 (q.2.getD 0)) :=
    IsPolyT.ofFun (by fun_prop)
  unfold fieldM
  exact ⟨IsPolyT.bind⟩

theorem LMPolyT_fold {X β γ : Type} [Enc X] [HasSize X] [Carried X] [Enc β] [HasSize β] [Carried β]
    [Enc γ] [HasSize γ] [Carried γ] {lcOf : X → LCtx} (hlc : PolyT lcOf)
    (B : Stepped (X × List ℕ) β) [IsPolyT B] {g : γ → β → γ}
    (hg : PolyT fun p : γ × β => g p.1 p.2) {c₀ : X → γ} (hc : PolyT c₀) :
    Nonempty (IsPolyT (lopFoldM lcOf B g c₀)) := by
  have hx : PolyT fun p : X × LIdx => (lcOf p.1, p.2) :=
    PolyT.prodMk (f := fun p : X × LIdx => lcOf p.1) (g := fun p : X × LIdx => p.2)
      (PolyT.comp (f := lcOf) (g := fun p : X × LIdx => p.1) hlc
        (PolyT.fst (f := fun p : X × LIdx => p) PolyT.id'))
      (PolyT.snd (f := fun p : X × LIdx => p) PolyT.id')
  have hf : PolyT fun p : X × LIdx => (p.1, lopEntry (lcOf p.1) p.2) :=
    PolyT.prodMk (f := fun p : X × LIdx => p.1) (g := fun p : X × LIdx => lopEntry (lcOf p.1) p.2)
      (PolyT.fst (f := fun p : X × LIdx => p) PolyT.id')
      (PolyT.comp (f := fun q : LCtx × LIdx => lopEntry q.1 q.2) (g := fun p : X × LIdx => (lcOf p.1, p.2))
        LPolyT_entry hx)
  have hM : IsPolyT (Stepped.mapIn (fun p : X × LIdx => (p.1, lopEntry (lcOf p.1) p.2)) B) :=
    IsPolyT.mapIn hf
  have hs : PolyT fun x : X => (lopStart (lcOf x)).map fun i => (x, i) :=
    optionMap (f := fun (x : X) (i : LIdx) => (x, i)) (o := fun x : X => lopStart (lcOf x))
      (by fun_prop) (PolyT.comp (f := fun lc : LCtx => lopStart lc) (g := lcOf) LPolyT_start hlc)
  have hn : PolyT fun p : X × LIdx => (lopNext (lcOf p.1) p.2).map fun i => (p.1, i) :=
    optionMap (f := fun (p : X × LIdx) (i : LIdx) => (p.1, i))
      (o := fun p : X × LIdx => lopNext (lcOf p.1) p.2)
      (by fun_prop) (PolyT.comp (f := fun q : LCtx × LIdx => lopNext q.1 q.2) (g := fun p : X × LIdx => (lcOf p.1, p.2))
        LPolyT_next hx)
  have hg' : PolyT fun p : γ × (X × LIdx) × β => g p.1 p.2.2 :=
    hg.comp (PolyT.prodMk (PolyT.fst PolyT.id') (PolyT.snd (PolyT.snd PolyT.id')))
  unfold lopFoldM
  exact ⟨IsPolyT.foldWhile hs hn hg' hc⟩

theorem LMPolyT_core : Nonempty (IsPolyT lwCoreM) := by
  obtain ⟨hP⟩ := RingCSP.WFree.primeFromM_isPolyT
  have hpad : PolyT fun z : ℕ × ℕ × ℕ × ℕ => lPadLen z.1 z.2.1 := by
    unfold lPadLen lMu
    fun_prop
  obtain ⟨hU⟩ := S2Basic_unaryM_isPolyT hpad
  obtain ⟨hF⟩ := LMPolyT_fieldM
  have hB : IsPolyT (Stepped.ofFun fun p : ((((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ) × List Bool) × List ℕ => p.2) :=
    IsPolyT.ofFun (by fun_prop)
  have hlc : PolyT fun q : (((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ) × List Bool =>
      ((q.1.1.2, q.1.1.1.1, q.1.1.1.2.1, q.1.1.1.2.2.1, q.1.2, q.2) : LCtx) := by
    fun_prop
  obtain ⟨hL⟩ := LMPolyT_fold hlc (Stepped.ofFun fun p : ((((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ) × List Bool) × List ℕ => p.2)
    (g := pickUpd) LPolyT_pickUpd (c₀ := fun q : ((((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ) × List Bool) =>
      ((q.1.1.1.2.2.2, 0, none) : ℕ × ℕ × Option (List ℕ))) (by fun_prop)
  have hP' : IsPolyT (Stepped.mapIn (fun q : (ℕ × ℕ × ℕ × ℕ) × List Unit => q.1.1 + 1) primeFromM) :=
    IsPolyT.mapIn (by fun_prop)
  have hF' : IsPolyT (Stepped.mapIn (fun q : ((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ =>
      (q.1.2, lMu q.1.1.1 q.1.1.2.1)) fieldM) :=
    IsPolyT.mapIn (by unfold lMu; fun_prop)
  have hL' : IsPolyT (Stepped.mapOut (lopFoldM (fun q : (((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ) × List Bool =>
      ((q.1.1.2, q.1.1.1.1, q.1.1.1.2.1, q.1.1.1.2.2.1, q.1.2, q.2) : LCtx))
      (Stepped.ofFun fun p : ((((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ) × List Bool) × List ℕ => p.2)
      pickUpd (fun q => (q.1.1.1.2.2.2, 0, none))) (fun r => r.2.2)) :=
    IsPolyT.mapOut (by fun_prop)
  have hN2 : IsPolyT (Stepped.bind (Stepped.mapIn (fun q : ((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ =>
      (q.1.2, lMu q.1.1.1 q.1.1.2.1)) fieldM)
      (Stepped.mapOut (lopFoldM (fun q : (((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ) × List Bool =>
          ((q.1.1.2, q.1.1.1.1, q.1.1.1.2.1, q.1.1.1.2.2.1, q.1.2, q.2) : LCtx))
        (Stepped.ofFun fun p : ((((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ) × List Bool) × List ℕ => p.2)
        pickUpd (fun q => (q.1.1.1.2.2.2, 0, none))) (fun r => r.2.2))) :=
    IsPolyT.bind
  have hN1 : IsPolyT (Stepped.bind (Stepped.mapIn (fun q : (ℕ × ℕ × ℕ × ℕ) × List Unit => q.1.1 + 1) primeFromM)
      (Stepped.bind (Stepped.mapIn (fun q : ((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ =>
          (q.1.2, lMu q.1.1.1 q.1.1.2.1)) fieldM)
        (Stepped.mapOut (lopFoldM (fun q : (((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ) × List Bool =>
            ((q.1.1.2, q.1.1.1.1, q.1.1.1.2.1, q.1.1.1.2.2.1, q.1.2, q.2) : LCtx))
          (Stepped.ofFun fun p : ((((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ) × List Bool) × List ℕ => p.2)
          pickUpd (fun q => (q.1.1.1.2.2.2, 0, none))) (fun r => r.2.2)))) :=
    IsPolyT.bind
  unfold lwCoreM
  exact ⟨IsPolyT.bind⟩

theorem LMPolyT_top : Nonempty (IsPolyT lopWriteM) := by
  obtain ⟨hC⟩ := LMPolyT_core
  have hI : IsPolyT (Stepped.mapIn lwPre lwCoreM) := IsPolyT.mapIn LPolyT_lwPre
  have hopt : PolyT optListWord := by
    have h : PolyT fun o : Option (List ℕ) =>
        (o.elim ([] : List Bool) (fun l => true :: encNats l)) :=
      optionElim (o := fun o : Option (List ℕ) => o) (d := fun _ : Option (List ℕ) => ([] : List Bool))
        (f := fun _ (l : List ℕ) => true :: encNats l)
        (PolyT.id') (PolyT.const ([] : List Bool))
        (PolyT.cons' (PolyT.const true) (RingCSP.OS.encNats_polyT.comp (PolyT.snd (f := fun p : Option (List ℕ) × List ℕ => p) PolyT.id')))
    exact h.congr fun o => by cases o <;> rfl
  unfold lopWriteM
  exact ⟨IsPolyT.mapOut hopt⟩

end RingCSP.Sparse2
