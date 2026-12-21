module

public import RingCSP.Group3.G3Defs
public import RingCSP.Front.PolyTDefs
public import ToTuring.Lib.List3
public import ToTuring.Lib.Table
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2

@[expose] public section

namespace RingCSP.Group3

open Groundwork

/-- The block literals of `(x, v)`. -/
private theorem TranslPolyT_blk (b : ℕ) : PolyT (fun q : ℕ × ℕ => blockLits b q.1 q.2) := by
  unfold blockLits
  exact PolyT.map (f := fun (q : ℕ × ℕ) (i : ℕ) => (b * q.1 + i, !q.2.testBit i))
    (l := fun _ : ℕ × ℕ => List.range b) (by fun_prop) (by fun_prop)

/-- The clause excluding a tuple. -/
private theorem TranslPolyT_forbid (b : ℕ) {α : Type} [Enc α] {sc t : α → List ℕ}
    (hsc : PolyT sc) (ht : PolyT t) : PolyT (fun x => forbidCl b (sc x) (t x)) := by
  unfold forbidCl
  exact PolyT.flatMap (f := fun (_ : α) (e : ℕ × ℕ) => blockLits b e.1 e.2)
    (PolyT.comp (TranslPolyT_blk b) (PolyT.snd PolyT.id')) (PolyT.zip hsc ht)

/-- The membership test. -/
private theorem TranslPolyT_memA :
    PolyT (fun q : ℕ × ℕ × List ℕ × List ℕ => memA q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold memA
  have hent : PolyT (fun q : ℕ × ℕ × List ℕ × List ℕ => q.2.2.1) := by fun_prop
  have hm : Unary (fun q : ℕ × ℕ × List ℕ × List ℕ => min q.2.1 q.2.2.1.length) :=
    Unary.of_le (Unary.of_length hent) (PolyT.min' (by fun_prop) (PolyT.length hent))
      (fun q => Nat.min_le_right _ _)
  have hr : PolyT (fun q : ℕ × ℕ × List ℕ × List ℕ => List.range (min q.2.1 q.2.2.1.length)) :=
    PolyT.range hm
  have hmap : PolyT (fun q : ℕ × ℕ × List ℕ × List ℕ =>
      (List.range (min q.2.1 q.2.2.1.length)).map fun i => (q.2.2.1.drop (i * q.1)).take q.1) :=
    PolyT.map (f := fun (q : ℕ × ℕ × List ℕ × List ℕ) (i : ℕ) => (q.2.2.1.drop (i * q.1)).take q.1)
      (by fun_prop) hr
  have hcon := PolyT.contains (b := fun q : ℕ × ℕ × List ℕ × List ℕ => q.2.2.2) (by fun_prop) hmap
  have hc : PolyT (fun q : ℕ × ℕ × List ℕ × List ℕ => decide (q.1 = 0)) :=
    PolyT.decide_eq (by fun_prop) (by fun_prop)
  have hpos : PolyT (fun q : ℕ × ℕ × List ℕ × List ℕ => decide (0 < q.2.1)) :=
    PolyT.decide_lt (by fun_prop) (by fun_prop)
  exact PolyT.ite' hc hpos hcon

/-- The membership-filter tests of one constraint, with the clauses of its forbidden tuples. -/
private theorem TranslPolyT_con (b r : ℕ) {α : Type} [Enc α] {C : α → CCon} (hC : PolyT C) :
    PolyT (fun x => conCls b r (C x)) := by
  unfold conCls
  have hC2 : PolyT (fun p : α × List ℕ => C p.1) := PolyT.comp hC (PolyT.fst PolyT.id')
  have hs : PolyT (fun p : α × List ℕ => (C p.1).1) := PolyT.fst hC2
  have hl : PolyT (fun p : α × List ℕ => (C p.1).1.length) := PolyT.length hs
  have ha : PolyT (fun p : α × List ℕ => (C p.1).2.1) := PolyT.fst (PolyT.snd hC2)
  have hent : PolyT (fun p : α × List ℕ => (C p.1).2.2) := PolyT.snd (PolyT.snd hC2)
  have ht : PolyT (fun p : α × List ℕ => p.2) := PolyT.snd PolyT.id'
  have hm : PolyT (fun p : α × List ℕ =>
      !memA (C p.1).1.length (C p.1).2.1 (C p.1).2.2 p.2) :=
    PolyT.not' (PolyT.comp TranslPolyT_memA (PolyT.prodMk hl (PolyT.prodMk ha (PolyT.prodMk hent ht))))
  have hK : PolyT (fun x : α => tupsOf b r (C x).1.length) :=
    PolyT.getD (PolyT.const ((List.range (r + 1)).map (tuples b)))
      (PolyT.length (PolyT.fst hC)) (PolyT.const ([] : List ℕ))
  have hF : PolyT (fun x : α => (tupsOf b r (C x).1.length).filter fun t =>
      !memA (C x).1.length (C x).2.1 (C x).2.2 t) :=
    PolyT.filter hm hK
  exact PolyT.map (f := fun (x : α) (t : List ℕ) => forbidCl b (C x).1 t)
    (TranslPolyT_forbid b hs (PolyT.snd PolyT.id')) hF

/-- The domain clauses. -/
private theorem TranslPolyT_dom (b : ℕ) {α : Type} [Enc α] {D : α → List ℕ} (hD : PolyT D) :
    PolyT (fun x => domCls b (D x)) := by
  unfold domCls
  have hlen : Unary (fun x : α => (D x).length) := Unary.of_length hD
  have hr : PolyT (fun x : α => List.range (D x).length) := PolyT.range hlen
  have hfl : PolyT (fun p : α × ℕ => (List.range (2 ^ b)).filter fun v => (D p.1).getD p.2 0 ≤ v) :=
    PolyT.filter (f := fun (p : α × ℕ) (v : ℕ) => decide ((D p.1).getD p.2 0 ≤ v))
      (by fun_prop) (by fun_prop)
  have hI : PolyT (fun p : α × ℕ =>
      ((List.range (2 ^ b)).filter fun v => (D p.1).getD p.2 0 ≤ v).map (blockLits b p.2)) :=
    PolyT.map (f := fun (p : α × ℕ) (v : ℕ) => blockLits b p.2 v)
      (PolyT.comp (TranslPolyT_blk b) (PolyT.prodMk (PolyT.snd (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id')))
      hfl
  exact PolyT.flatMap (f := fun (x : α) (i : ℕ) =>
      ((List.range (2 ^ b)).filter fun v => (D x).getD i 0 ≤ v).map (blockLits b i)) hI hr

/-- **Group3-07.** The translation is polynomial-time. -/
theorem transl_polyT (b r : ℕ) : PolyT (transl b r) := by
  have hD : PolyT (fun p : CT => p.2.1) := by fun_prop
  have hCon : PolyT (fun p : CT => p.2.2.flatMap (conCls b r)) :=
    PolyT.flatMap (f := fun (_ : CT) (c : CCon) => conCls b r c)
      (TranslPolyT_con b r (C := fun q : CT × CCon => q.2) (PolyT.snd PolyT.id')) (PolyT.snd (PolyT.snd PolyT.id'))
  have hDom : PolyT (fun p : CT => domCls b p.2.1) := TranslPolyT_dom b hD
  have hMul : PolyT (fun p : CT => b * p.2.1.length) :=
    PolyT.mul (PolyT.const b) (PolyT.length hD)
  show PolyT (fun p : CT => (b * p.2.1.length, domCls b p.2.1 ++ p.2.2.flatMap (conCls b r)))
  exact PolyT.prodMk hMul (PolyT.append hDom hCon)

end RingCSP.Group3
