module

public import RingCSP.SpaceLogW2.VLDefs
public import RingCSP.WFree.PtPolyT
public import RingCSP.Value.PrepPolyT
public import RingCSP.Value.ExecPolyT

@[expose] public section

namespace RingCSP.SpaceLogW2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Alg RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont
  RingCSP.ContSp RingCSP.Value RingCSP.WFree

/-! ### Copies of the private cost lemma of `Value/ExecPolyT.lean` -/

private theorem VLPolyT_len_getD_nat (l : List ℕ) (i d : ℕ) :
    len (l.getD i d) ≤ len l + len d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp
  | some v =>
    have hm : v ∈ l := List.mem_of_getElem? h
    have := len_le_of_mem hm
    simp only [Option.getD_some]
    omega

private theorem VLPolyT_idx :
    PolyT fun p : List ℕ × List ℕ × List ℕ => idxQ p.1 p.2.1 p.2.2 := by
  have h : PolyT fun p : List ℕ × List ℕ × List ℕ => p.2.1.foldr
      (fun x acc => p.2.2.getD (p.2.1.countP (fun y => decide (y < x))) 0 + p.1.getD x 1 * acc) 0 := by
    refine PolyT.foldr_add
      (g := fun (p : List ℕ × List ℕ × List ℕ) (x acc : ℕ) =>
        p.2.2.getD (p.2.1.countP (fun y => decide (y < x))) 0 + p.1.getD x 1 * acc)
      (l := fun p : List ℕ × List ℕ × List ℕ => p.2.1) (by fun_prop) (by fun_prop) (by fun_prop)
      ⟨fun n => n + n + 20, (PB.id'.add PB.id').add (PB.const 20), ?_⟩
    intro p c e _
    set y := p.2.2.getD (p.2.1.countP (fun y => decide (y < e))) 0
    set d := p.1.getD e 1
    have h1 : y + d * c ≤ d * c + d * c + y := by omega
    have h2 := len_nat_mono h1
    have h3 := PolyT.len_dbl_add_le (d * c) y
    have h4 := PolyT.len_mul_le d c
    have hy : len y ≤ len p.2.2 + len (0 : ℕ) := VLPolyT_len_getD_nat _ _ _
    have hd : len d ≤ len p.1 + len (1 : ℕ) := VLPolyT_len_getD_nat _ _ _
    show len (y + d * c) ≤ len c + (len p + len p + 20)
    have hp1 : len p = len p.1 + len p.2 + 2 := len_pair _ _
    have hp2 : len p.2 = len p.2.1 + len p.2.2 + 2 := len_pair _ _
    have l0 : len (0 : ℕ) = 2 := by rw [len_nat]; rfl
    have l1 : len (1 : ℕ) = 5 := by rw [len_nat]; rfl
    omega
  exact h.congr fun p => rfl

private theorem VLPolyT_idx' {α : Type} [Enc α] {f g h : α → List ℕ} (hf : PolyT f) (hg : PolyT g)
    (hh : PolyT h) : PolyT fun x => idxQ (f x) (g x) (h x) :=
  PolyT.comp (f := fun p : List ℕ × List ℕ × List ℕ => idxQ p.1 p.2.1 p.2.2)
    (g := fun x => (f x, g x, h x)) VLPolyT_idx (PolyT.prodMk hf (PolyT.prodMk hg hh))

private theorem VLPolyT_cost :
    PolyT fun p : List ℕ × List VCon × UO => costQ p.1 p.2.1 p.2.2 := by
  have hr : PolyT fun p : List ℕ × List VCon × UO => p.2.1.getD p.2.2.1 ([], []) := by fun_prop
  have hi : PolyT fun p : List ℕ × List VCon × UO =>
      idxQ p.1 (p.2.1.getD p.2.2.1 ([], [])).1 p.2.2.2 :=
    VLPolyT_idx' (by fun_prop) (PolyT.fst hr) (by fun_prop)
  have h : PolyT fun p : List ℕ × List VCon × UO =>
      (p.2.1.getD p.2.2.1 ([], [])).2.getD (idxQ p.1 (p.2.1.getD p.2.2.1 ([], [])).1 p.2.2.2) 0 :=
    PolyT.getD (PolyT.snd hr) hi (by fun_prop)
  exact h.congr fun p => rfl

/-! ### Helpers for the engine instance `vlBC` -/

private theorem VLPolyT_nats : PolyT fun p : VPrep => (vlInst p).nats := by
  have h : PolyT fun p : VPrep => [p.dom.length] ++ p.dom ++ [p.R.length] ++
      (p.R.map fun c : VCon => c.1.length :: c.1 ++ c.2).flatten := by
    unfold VPrep.dom VPrep.R
    fun_prop
  refine h.congr fun p => ?_
  simp [vlInst, VInst.nats, List.map_map, Function.comp_def]

private theorem VLPolyT_dat : PolyT vlDat := by
  unfold vlDat
  exact PolyT.cons' (PolyT.const (0 : ℕ)) VLPolyT_nats

private theorem VLPolyT_sdRep : PolyT fun sd : SData => sd.rep :=
  PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)

private theorem VLPolyT_sdDom {α : Type} [Enc α] {g : α → SData} (h : PolyT g) :
    PolyT fun x => (g x).dom := by
  have h2 : PolyT fun sd : SData => sd.dom :=
    (PolyT.fst (PolyT.snd (PolyT.snd VLPolyT_sdRep))).congr fun _ => rfl
  exact h2.comp h

private theorem VLPolyT_sdSc {α : Type} [Enc α] {g : α → SData} (h : PolyT g) :
    PolyT fun x => (g x).sc := by
  have h2 : PolyT fun sd : SData => sd.sc :=
    (PolyT.snd (PolyT.snd (PolyT.snd VLPolyT_sdRep))).congr fun _ => rfl
  exact h2.comp h

private theorem VLPolyT_bc : PolyT vlBC := by
  have hsd : PolyT fun p : VPrep => p.sd := by
    unfold VPrep.sd
    fun_prop
  have hd : PolyT fun p : VPrep => p.sd.dom := VLPolyT_sdDom hsd
  have hs : PolyT fun p : VPrep => p.sd.sc := VLPolyT_sdSc hsd
  unfold vlBC
  exact PolyT.prodMk VLPolyT_dat (PolyT.prodMk hd (PolyT.prodMk hs (by fun_prop)))

private theorem VLPolyT_h' : PolyT fun p : VPrep => p.h' := by
  unfold VPrep.h'
  fun_prop

/-! ### `vlEv` -/

/-- **V1.** The evaluator is polynomial-time. -/
theorem vlEv_polyT : PolyT fun q : List ℕ × ℕ × List ℕ => vlEv q.1 q.2.1 q.2.2 := by
  have hP : PolyT fun q : List ℕ × ℕ × List ℕ => parseV q.1 :=
    parseV_polyT.comp (g := fun q : List ℕ × ℕ × List ℕ => q.1) (by fun_prop)
  have hD : PolyT fun q : List ℕ × ℕ × List ℕ => (parseV q.1).2.2.1 :=
    PolyT.comp (f := fun v : ℕ × VT => v.2.2.1) (g := fun q : List ℕ × ℕ × List ℕ => parseV q.1)
      (by fun_prop) hP
  have hR : PolyT fun q : List ℕ × ℕ × List ℕ => (parseV q.1).2.2.2 :=
    PolyT.comp (f := fun v : ℕ × VT => v.2.2.2) (g := fun q : List ℕ × ℕ × List ℕ => parseV q.1)
      (by fun_prop) hP
  have hC : PolyT fun q : List ℕ × ℕ × List ℕ =>
      costQ (parseV q.1).2.2.1 (parseV q.1).2.2.2 (q.2.1, q.2.2) :=
    PolyT.comp (f := fun p : List ℕ × List VCon × UO => costQ p.1 p.2.1 p.2.2)
      (g := fun q : List ℕ × ℕ × List ℕ =>
        ((parseV q.1).2.2.1, (parseV q.1).2.2.2, (q.2.1, q.2.2)))
      VLPolyT_cost (PolyT.prodMk hD (PolyT.prodMk hR (by fun_prop)))
  have h : PolyT fun q : List ℕ × ℕ × List ℕ =>
      some (costQ (parseV q.1).2.2.1 (parseV q.1).2.2.2 (q.2.1, q.2.2)) := by
    fun_prop
  exact h.congr fun q => rfl

/-! ### The machine -/

private theorem VLPolyT_singleton : PolyT fun b : Bool => [b] :=
  PolyT.cons' (PolyT.id' (α := Bool)) (PolyT.const ([] : List Bool))

private theorem VLPolyT_len : PolyT vlLen := by
  unfold vlLen VPrep.R VPrep.h'
  fun_prop

private theorem VLPolyT_acc : PolyT fun p : Bool × ℕ × ℕ => vlAcc p.1 p.2.1 p.2.2 := by
  have hA : PolyT fun p : Bool × ℕ × ℕ => decide (p.1 = true ∨ p.2.2 ≠ 0) :=
    PolyT.decide_or (by fun_prop) (by fun_prop)
  refine hA.congr fun p => ?_
  rcases p with ⟨a, _, v⟩
  cases a <;> simp [vlAcc]

/-- The loop `foldRange` is `IsPolyT` (as `IsPolyT.foldRange`, `ToTuring/Poly/Range.lean`, which is
not in this file's import closure; the proof is that one, copied). -/
@[instance_reducible] private def VLPolyT_foldRange {α β γ : Type} [Enc α] [HasSize α] [Carried α]
    [Enc β] [HasSize γ] [Enc γ] [Carried γ] {N : α → ℕ} {M : Stepped (α × ℕ) β} [IsPolyT M]
    {g : γ → ℕ → β → γ} {c₀ : α → γ} (hN : PolyT N) (hg : PolyT fun p : γ × ℕ × β => g p.1 p.2.1 p.2.2)
    (hc : PolyT c₀) : IsPolyT (Stepped.foldRange N M g c₀) := by
  have hs : PolyT (Stepped.rangeStart N) := by unfold Stepped.rangeStart; fun_prop
  have hn : PolyT (Stepped.rangeNext N) := by unfold Stepped.rangeNext; fun_prop
  exact IsPolyT.foldWhile hs hn
    (by unfold Stepped.rangeG; exact PolyT.comp (g := fun p : γ × (α × ℕ) × β => (p.1, p.2.1.2, p.2.2)) hg (by fun_prop)) hc

/-- **V1.** The machine is `IsPolyT`. -/
theorem vlM_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (vlM c1 cp x0)) := by
  obtain ⟨hE⟩ := engPtM_isPolyT c1 cp x0 hx htab vlEv vlEv_polyT
  have : IsPolyT (engPtM c1 cp x0 vlEv) := hE
  have hMap : PolyT fun z : VPrep × ℕ => (vlBC z.1, z.1.h' + z.2) :=
    PolyT.prodMk (VLPolyT_bc.comp (g := fun z : VPrep × ℕ => z.1) (by fun_prop))
      (PolyT.add (VLPolyT_h'.comp (g := fun z : VPrep × ℕ => z.1) (by fun_prop))
        (by fun_prop))
  have : IsPolyT (Stepped.mapIn (fun z : VPrep × ℕ => (vlBC z.1, z.1.h' + z.2))
      (engPtM c1 cp x0 vlEv)) := IsPolyT.mapIn hMap
  have : IsPolyT (vlRound c1 cp x0) := by
    unfold vlRound
    exact IsPolyT.mapIn hMap
  have hLoop : IsPolyT (vlLoopM c1 cp x0) := by
    unfold vlLoopM
    exact VLPolyT_foldRange VLPolyT_len VLPolyT_acc (PolyT.const false)
  have : IsPolyT (Stepped.ofFun (id : Bool → Bool)) := IsPolyT.ofFun PolyT.id'
  have : IsPolyT (Stepped.branch vSel (Stepped.ofFun (id : Bool → Bool)) (vlLoopM c1 cp x0)) :=
    IsPolyT.branch vSel_polyT
  unfold vlM
  exact ⟨IsPolyT.mapOut VLPolyT_singleton⟩

end RingCSP.SpaceLogW2
