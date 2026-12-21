module

public import RingCSP.HSM.Defs
public import RingCSP.Cont.IOPolyT
public import RingCSP.Group3.Decode
public import ToTuring.Lib.List3
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2
public import ToTuring.Lib.Int

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

theorem B12_zdec_polyT : PolyT zdec := by
  have hc : PolyT fun k : ℕ => decide (k % 2 = 0) :=
    PolyT.decide_eq (f := fun k : ℕ => k % 2) (g := fun _ => 0)
      (PolyT.mod PolyT.id' (PolyT.const 2)) (PolyT.const 0)
  have hf : PolyT fun k : ℕ => ((k / 2 : ℕ) : ℤ) :=
    PolyT.natCast (PolyT.div PolyT.id' (PolyT.const 2))
  have hg : PolyT fun k : ℕ => -(((k + 1) / 2 : ℕ) : ℤ) :=
    PolyT.negZ (PolyT.natCast (PolyT.div (PolyT.add PolyT.id' (PolyT.const 1)) (PolyT.const 2)))
  unfold zdec
  exact PolyT.ite' (c := fun k : ℕ => k % 2 = 0) hc hf hg

theorem B12_arc_polyT {α : Type} [Enc α] :
    PolyT fun p : α × (ℕ × ℕ × ℕ) => (p.2.1, p.2.2.1, zdec p.2.2.2) := by
  have hz := B12_zdec_polyT
  fun_prop

theorem B12_hM_polyT {α : Type} [Enc α] {I : α → HI} (hI : PolyT I) :
    PolyT fun x => hM (I x) := by
  have h1 : PolyT fun x => (I x).2.2 := PolyT.comp (f := fun t : HI => t.2.2) (by fun_prop) hI
  exact PolyT.length h1

theorem B12_hRc_polyT {α : Type} [Enc α] {I : α → HI} (hI : PolyT I) :
    PolyT fun x => hRc (I x) := by
  have h1 : PolyT fun x => (I x).1 := PolyT.comp (f := fun t : HI => t.1) (by fun_prop) hI
  exact PolyT.min' h1 (B12_hM_polyT hI)

theorem B12_natBeq (a b : ℕ) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem B12_hNe {α : Type} [Enc α] {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT fun x => (f x != g x) :=
  (PolyT.not' (PolyT.decide_eq hf hg)).congr fun x => by simp [bne, B12_natBeq]

theorem B12_beq {α : Type} [Enc α] {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT fun x => (f x == g x) :=
  (PolyT.decide_eq hf hg).congr fun x => (B12_natBeq (f x) (g x)).symm

theorem B12_hsDec_polyT : PolyT hsDec := by
  have hL : PolyT fun w : List Bool => RingCSP.Group3.decNats w := RingCSP.Group3.decNats_polyT
  have hT : PolyT fun w : List Bool => RingCSP.Cont.parseDig ((RingCSP.Group3.decNats w).drop 1) :=
    PolyT.comp (f := RingCSP.Cont.parseDig) RingCSP.Cont.parseDig_polyT (by fun_prop)
  have hA := B12_arc_polyT (α := List Bool)
  unfold hsDec
  simp only
  fun_prop

-- Generic pieces of `decZ`, with abstract base, digit list and bounds.

theorem B12_hN {α : Type} [Enc α] {B : α → ℕ} (hB : PolyT B) :
    PolyT fun p : α × ℕ => (p.2 != B p.1 - 1) :=
  B12_hNe (f := fun p : α × ℕ => p.2) (g := fun p : α × ℕ => B p.1 - 1) (by fun_prop) (by fun_prop)

theorem B12_hE {α : Type} [Enc α] {B : α → ℕ} (hB : PolyT B) :
    PolyT fun p : α × ℕ => (p.2 == B p.1 - 1) :=
  B12_beq (f := fun p : α × ℕ => p.2) (g := fun p : α × ℕ => B p.1 - 1) (by fun_prop) (by fun_prop)

theorem B12_tw {α : Type} [Enc α] {B : α → ℕ} {D : α → List ℕ} (hB : PolyT B) (hD : PolyT D) :
    PolyT fun x => (D x).takeWhile (fun d => d != B x - 1) :=
  PolyT.takeWhile (f := fun x d => d != B x - 1) (B12_hN hB) hD

theorem B12_dwAll {α : Type} [Enc α] {B : α → ℕ} {D : α → List ℕ} (hB : PolyT B) (hD : PolyT D) :
    PolyT fun x => ((D x).dropWhile (fun d => d != B x - 1)).all (fun d => d == B x - 1) :=
  PolyT.all (f := fun x d => d == B x - 1) (B12_hE hB)
    (PolyT.dropWhile (f := fun x d => d != B x - 1) (B12_hN hB) hD)

theorem B12_incr {α : Type} [Enc α] {Z : α → List ℕ} (hZ : PolyT Z) :
    PolyT fun x => incrB (Z x) := by
  have hlt : PolyT fun q : α × (ℕ × ℕ) => decide (q.2.1 < q.2.2) :=
    PolyT.decide_lt (f := fun q : α × (ℕ × ℕ) => q.2.1) (g := fun q : α × (ℕ × ℕ) => q.2.2)
      (by fun_prop) (by fun_prop)
  unfold incrB
  exact PolyT.all (f := fun (_ : α) (p : ℕ × ℕ) => decide (p.1 < p.2)) hlt (PolyT.zip hZ (PolyT.tail hZ))

theorem B12_allLt {α : Type} [Enc α] {Z : α → List ℕ} {M : α → ℕ} (hZ : PolyT Z) (hM' : PolyT M) :
    PolyT fun x => (Z x).all (fun d => decide (d < M x)) :=
  PolyT.all (f := fun x d => decide (d < M x))
    (PolyT.decide_lt (f := fun p : α × ℕ => p.2) (g := fun p : α × ℕ => M p.1) (by fun_prop)
      (PolyT.comp (f := M) hM' (by fun_prop))) hZ

theorem B12_lenLt {α : Type} [Enc α] {Z : α → List ℕ} {R : α → ℕ} (hZ : PolyT Z) (hR : PolyT R) :
    PolyT fun x => decide ((Z x).length < R x) :=
  PolyT.decide_lt (f := fun x => (Z x).length) (g := R) (PolyT.length hZ) hR

theorem B12_powLt {α : Type} [Enc α] {i B R : α → ℕ} (hi : PolyT i) (hB : PolyT B)
    (hU : Unary R) : PolyT fun x => decide (i x < B x ^ R x) :=
  PolyT.decide_lt (f := i) (g := fun x => B x ^ R x) hi (PolyT.pow_unary hB hU)

theorem B12_digs_gen {α : Type} [Enc α] {I : α → HI} {i : α → ℕ} (hI : PolyT I) (hi : PolyT i) :
    PolyT fun x => digs ((I x).2.1 * (I x).2.1) (hRc (I x)) (i x) := by
  have hn : PolyT fun x => (I x).2.1 := PolyT.comp (f := fun t : HI => t.2.1) (by fun_prop) hI
  have hB : PolyT fun x => (I x).2.1 * (I x).2.1 := PolyT.mul hn hn
  have hU : Unary fun x => hRc (I x) := by
    have hq : PolyT fun x => (I x).1 := PolyT.comp (f := fun t : HI => t.1) (by fun_prop) hI
    have hl : PolyT fun x => (I x).2.2 := PolyT.comp (f := fun t : HI => t.2.2) (by fun_prop) hI
    exact PolyT.unary_min_length hq hl
  have hL : PolyT fun x => List.range (hRc (I x)) := PolyT.range hU
  have hd : PolyT fun q : α × ℕ =>
      i q.1 / ((I q.1).2.1 * (I q.1).2.1) ^ q.2 % ((I q.1).2.1 * (I q.1).2.1) := by
    have hq1 : PolyT fun q : α × ℕ => i q.1 := PolyT.comp (f := i) hi (by fun_prop)
    have hq2 : PolyT fun q : α × ℕ => (I q.1).2.1 * (I q.1).2.1 :=
      PolyT.comp (f := fun x => (I x).2.1 * (I x).2.1) hB (by fun_prop)
    exact PolyT.mod (PolyT.div_pow hq1 hq2 (by fun_prop)) hq2
  exact (PolyT.map (f := fun x p => i x / ((I x).2.1 * (I x).2.1) ^ p % ((I x).2.1 * (I x).2.1))
    (l := fun x => List.range (hRc (I x))) hd hL).congr fun x => rfl

theorem B12_bif_eq {β : Type} (b : Bool) (s n : β) :
    (bif b then s else n) = (if b = true then s else n) := by
  cases b <;> rfl

theorem B12_decZ_gen {α : Type} [Enc α] {I : α → HI} {i : α → ℕ} (hI : PolyT I) (hi : PolyT i) :
    PolyT fun x => decZ (I x) (i x) := by
  have hn : PolyT fun x => (I x).2.1 := PolyT.comp (f := fun t : HI => t.2.1) (by fun_prop) hI
  have hB : PolyT fun x => (I x).2.1 * (I x).2.1 := PolyT.mul hn hn
  have hU : Unary fun x => hRc (I x) := by
    have hq : PolyT fun x => (I x).1 := PolyT.comp (f := fun t : HI => t.1) (by fun_prop) hI
    have hl : PolyT fun x => (I x).2.2 := PolyT.comp (f := fun t : HI => t.2.2) (by fun_prop) hI
    exact PolyT.unary_min_length hq hl
  have hR := B12_hRc_polyT hI
  have hMM := B12_hM_polyT hI
  have hD := B12_digs_gen hI hi
  have hZ := B12_tw hB hD
  have hcond := PolyT.and' (PolyT.and' (PolyT.and' (PolyT.and' (B12_dwAll hB hD) (B12_incr hZ))
    (B12_allLt hZ hMM)) (B12_lenLt hZ hR)) (B12_powLt hi hB hU)
  have hdec := PolyT.cond' hcond (PolyT.some' hZ) (PolyT.const none)
  exact hdec.congr fun x => by
    unfold decZ
    dsimp only
    exact B12_bif_eq _ _ _

theorem B12_decZ_polyT : PolyT fun x : HI × ℕ => decZ x.1 x.2 :=
  B12_decZ_gen (I := fun x : HI × ℕ => x.1) (i := fun x : HI × ℕ => x.2) (by fun_prop) (by fun_prop)

theorem B12_hsPrep_polyT : PolyT hsPrep := by
  have hc : PolyT fun x : HI × ℕ => decide (x.1.2.1 ≤ hM x.1) :=
    PolyT.decide_le (f := fun x : HI × ℕ => x.1.2.1) (g := fun x : HI × ℕ => hM x.1) (by fun_prop)
      (B12_hM_polyT (I := fun x : HI × ℕ => x.1) (by fun_prop))
  have hO : PolyT fun x : HI × ℕ => (decZ x.1 x.2).map fun Zl => (x.1, Zl) :=
    PolyT.optionMap (f := fun x Zl => (x.1, Zl)) (o := fun x : HI × ℕ => decZ x.1 x.2)
      (by fun_prop) B12_decZ_polyT
  unfold hsPrep
  exact PolyT.ite' (c := fun x : HI × ℕ => x.1.2.1 ≤ hM x.1) hc hO (PolyT.const none)

theorem hsIn_polyT : PolyT fun w : List Bool => hsPrep (hsDec w) :=
  PolyT.comp (f := hsPrep) B12_hsPrep_polyT B12_hsDec_polyT

theorem hsSel_polyT : PolyT hsSel := by
  have h : PolyT fun o : Option (HI × List ℕ) =>
      o.elim (Sum.inr () : (HI × List ℕ) ⊕ Unit) (fun p => (Sum.inl p : (HI × List ℕ) ⊕ Unit)) :=
    PolyT.optionElim (o := fun o : Option (HI × List ℕ) => o)
      (d := fun _ => (Sum.inr () : (HI × List ℕ) ⊕ Unit))
      (f := fun _ p => (Sum.inl p : (HI × List ℕ) ⊕ Unit)) (by fun_prop) (by fun_prop) (by fun_prop)
  exact h.congr fun o => by cases o <;> rfl

theorem entryWord_polyT : PolyT entryWord := by
  have h : PolyT fun o : Option (List Bool) => o.elim [false] (fun m => true :: m) :=
    PolyT.optionElim (o := fun o : Option (List Bool) => o) (d := fun _ => [false])
      (f := fun _ m => true :: m) (by fun_prop) (by fun_prop) (by fun_prop)
  exact h.congr fun o => by cases o <;> rfl

theorem B12_alsxD_polyT {α : Type} [Enc α] {n r : α → ℕ} (hn : PolyT n) (hr : PolyT r) :
    PolyT fun x => alsxD (n x) (r x) := by
  unfold alsxD
  fun_prop

theorem finish_polyT : PolyT finish := by
  unfold finish
  have hcnt : PolyT fun q : ((HI × List ℕ) × ℕ) × List ℕ => q.1.2 := by fun_prop
  have hD : PolyT fun p : ((((HI × List ℕ) × ℕ) × List ℕ) × ℕ) =>
      alsxD p.1.1.1.1.2.1 p.1.1.1.1.1 := by
    exact B12_alsxD_polyT (α := (((HI × List ℕ) × ℕ) × List ℕ) × ℕ)
      (n := fun p => p.1.1.1.1.2.1) (r := fun p => p.1.1.1.1.1) (by fun_prop) (by fun_prop)
  have hmap : PolyT fun q : ((HI × List ℕ) × ℕ) × List ℕ =>
      q.2.map fun c' => decide (q.1.2 ≤ alsxD q.1.1.1.2.1 q.1.1.1.1 * c') :=
    PolyT.map (f := fun (q : ((HI × List ℕ) × ℕ) × List ℕ) (c' : ℕ) =>
        decide (q.1.2 ≤ alsxD q.1.1.1.2.1 q.1.1.1.1 * c'))
      (l := fun q => q.2)
      (PolyT.decide_le (f := fun p : (((HI × List ℕ) × ℕ) × List ℕ) × ℕ => p.1.1.2)
        (g := fun p => alsxD p.1.1.1.1.2.1 p.1.1.1.1.1 * p.2) (by fun_prop)
        (PolyT.mul hD (by fun_prop)))
      (by fun_prop)
  have hc : PolyT fun q : ((HI × List ℕ) × ℕ) × List ℕ => decide (q.1.2 = 0) :=
    PolyT.decide_eq hcnt (PolyT.const 0)
  exact PolyT.ite' (c := fun q : ((HI × List ℕ) × ℕ) × List ℕ => q.1.2 = 0) hc
    (PolyT.const none) (PolyT.some' hmap)

end RingCSP.HSM
