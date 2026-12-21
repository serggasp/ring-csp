module

public import RingCSP.Group3W.WideDefs
public import RingCSP.Group3W.LeafInPolyT
public import ToTuring.Lib.List3

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSP.Front RingCSP.Main

private theorem OPolyT_lookup (x : ℕ) (U : List (ℕ × Bool)) :
    List.lookup x U = (U.find? fun q => q.1 == x).map Prod.snd := by
  induction U with
  | nil => rfl
  | cons q U ih =>
    rcases q with ⟨a, b⟩
    have hc : (a == x) = (x == a) := Bool.beq_comm
    cases h : x == a
    · rw [List.lookup, h, List.find?_cons, hc, h]; exact ih
    · rw [List.lookup, h, List.find?_cons, hc, h]; rfl

private theorem OPolyT_lookupP {α : Type} [Enc α] {U : α → List (ℕ × Bool)} {x : α → ℕ}
    (hU : PolyT U) (hx : PolyT x) : PolyT fun a => List.lookup (x a) (U a) := by
  have h : PolyT fun a => ((U a).find? fun q => q.1 == x a).map Prod.snd :=
    PolyT.optionMap (f := fun _ (q : ℕ × Bool) => q.2) (by fun_prop)
      (PolyT.find? (f := fun a (q : ℕ × Bool) => q.1 == x a)
        (PolyT.beq' (by fun_prop) (hx.comp (by fun_prop))) hU)
  exact h.congr fun a => (OPolyT_lookup _ _).symm

private theorem OPolyT_litFixed : PolyT fun p : List (ℕ × Bool) × (ℕ × Bool) => litFixed p.1 p.2 := by
  unfold litFixed
  exact PolyT.optionIsSome (OPolyT_lookupP (by fun_prop) (by fun_prop))

private theorem OPolyT_litTrue : PolyT fun p : List (ℕ × Bool) × (ℕ × Bool) => litTrue p.1 p.2 := by
  unfold litTrue
  exact PolyT.beq' (OPolyT_lookupP (by fun_prop) (by fun_prop)) (by fun_prop)

theorem simpCl_polyT :
    PolyT fun p : List (ℕ × Bool) × List (ℕ × Bool) => simpCl p.1 p.2 := by
  unfold simpCl
  have h1 : PolyT fun p : List (ℕ × Bool) × List (ℕ × Bool) => p.2.any (litTrue p.1) :=
    PolyT.any (f := fun (p : List (ℕ × Bool) × List (ℕ × Bool)) l => litTrue p.1 l)
      (l := fun p => p.2)
      (OPolyT_litTrue.comp (g := fun q : (List (ℕ × Bool) × List (ℕ × Bool)) × (ℕ × Bool) =>
        (q.1.1, q.2)) (by fun_prop)) (by fun_prop)
  have h2 : PolyT fun p : List (ℕ × Bool) × List (ℕ × Bool) =>
      p.2.any (fun l => p.2.contains (l.1, !l.2)) :=
    PolyT.any (f := fun (p : List (ℕ × Bool) × List (ℕ × Bool)) (l : ℕ × Bool) =>
        p.2.contains (l.1, !l.2)) (l := fun p => p.2)
      (PolyT.contains (b := fun q : (List (ℕ × Bool) × List (ℕ × Bool)) × (ℕ × Bool) =>
          (q.2.1, !q.2.2)) (l := fun q => q.1.2)
        (PolyT.prodMk (by fun_prop) (PolyT.not' (by fun_prop))) (by fun_prop))
      (by fun_prop)
  have h3 : PolyT fun p : List (ℕ × Bool) × List (ℕ × Bool) =>
      (p.2.filter fun l => !litFixed p.1 l).dedup :=
    PolyT.dedup (PolyT.filter (f := fun (p : List (ℕ × Bool) × List (ℕ × Bool)) l => !litFixed p.1 l)
      (l := fun p => p.2)
      (PolyT.not' (OPolyT_litFixed.comp (g := fun q : (List (ℕ × Bool) × List (ℕ × Bool)) × (ℕ × Bool) =>
        (q.1.1, q.2)) (by fun_prop))) (by fun_prop))
  exact PolyT.cond' (PolyT.or' h1 h2) (PolyT.const none) (PolyT.some' h3)

private theorem OPolyT_fm : PolyT fun y : ONd => y.1.filterMap (simpCl y.2.2) :=
  PolyT.filterMap (f := fun (y : ONd) c => simpCl y.2.2 c) (simpCl_polyT.comp (g := fun q : ONd × List (ℕ × Bool) => (q.1.2.2, q.2))
    (by fun_prop)) (by fun_prop)

theorem oSettle_polyT (k' : ℕ) : PolyT (oSettle k') := by
  unfold oSettle
  have h1 : PolyT fun y : ONd =>
      (y.1.filterMap (simpCl y.2.2)).filter (fun c => decide (k' < c.length)) :=
    PolyT.filter (f := fun (_ : ONd) (c : List (ℕ × Bool)) => decide (k' < c.length))
      (PolyT.decide_lt (PolyT.const _) (PolyT.length (by fun_prop))) OPolyT_fm
  have h2 : PolyT fun y : ONd =>
      (y.1.filterMap (simpCl y.2.2)).filter (fun c => decide (c.length ≤ k')) :=
    PolyT.filter (f := fun (_ : ONd) (c : List (ℕ × Bool)) => decide (c.length ≤ k'))
      (PolyT.decide_le (PolyT.length (by fun_prop)) (PolyT.const _)) OPolyT_fm
  exact PolyT.prodMk h1 (PolyT.prodMk (PolyT.append (by fun_prop) h2) (by fun_prop))

private theorem OPolyT_negL {α : Type} [Enc α] {P : α → List (ℕ × Bool)} (hP : PolyT P) :
    PolyT fun a => negL (P a) := by
  unfold negL
  exact PolyT.map (f := fun (_ : α) (l : ℕ × Bool) => (l.1, !l.2))
    (PolyT.prodMk (by fun_prop) (PolyT.not' (by fun_prop))) hP

theorem oStepN_polyT (k' : ℕ) : PolyT (oStepN k') := by
  unfold oStepN
  have hh : PolyT fun y : ONd => y.1.headD [] := PolyT.headD (by fun_prop) (PolyT.const _)
  have ht : PolyT fun y : ONd => y.1.tail := PolyT.tail (by fun_prop)
  have hA : PolyT fun y : ONd => (y.1.tail, (y.1.headD []).take k' :: y.2.1, y.2.2) :=
    PolyT.prodMk ht (PolyT.prodMk (PolyT.cons' (PolyT.take (PolyT.const _) hh) (by fun_prop))
      (by fun_prop))
  have hB : PolyT fun y : ONd => oSettle k' ((y.1.headD []).drop k' :: y.1.tail, y.2.1,
      y.2.2 ++ negL ((y.1.headD []).take k')) :=
    (oSettle_polyT k').comp (PolyT.prodMk (PolyT.cons' (PolyT.drop (PolyT.const _) hh) ht)
      (PolyT.prodMk (by fun_prop)
        (PolyT.append (by fun_prop) (OPolyT_negL (PolyT.take (PolyT.const _) hh)))))
  exact PolyT.cond' (PolyT.isEmpty (by fun_prop)) (PolyT.const none)
    (PolyT.some' (PolyT.prodMk hA hB))

theorem oStep_polyT (k' : ℕ) : PolyT (oStep k') := by
  have h : PolyT fun y : ODn => oStepN k' y.1 := (oStepN_polyT k').comp (by fun_prop)
  exact PolyT.optionMap (f := fun (y : ODn) (lh : ONd × ONd) =>
    ((lh.1, y.2), (lh.2, y.2))) (by fun_prop) h

theorem oRoot_polyT (k' : ℕ) : PolyT (oRoot k') := by
  have h : PolyT fun p : OIn => oSettle k' (p.1, [], []) :=
    (oSettle_polyT k').comp (by fun_prop)
  exact PolyT.prodMk h (by fun_prop)

end RingCSP.Group3W
