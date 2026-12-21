module

public import RingCSP.Zamir.ZHashPolyT
public import RingCSP.Cont.IOPolyT

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

theorem decOpt_polyT : PolyT decOpt := by
  have hlen : PolyT fun w : List Bool => w.length := PolyT.length PolyT.id'
  have hc : PolyT fun w : List Bool => decide (w.length = 0) :=
    PolyT.decide_eq hlen (PolyT.const 0)
  have hd : PolyT fun w : List Bool => w.drop 1 := PolyT.drop (PolyT.const 1) PolyT.id'
  have hs : PolyT fun w : List Bool => some (Groundwork.PolyT.bval (w.drop 1)) :=
    PolyT.some' (PolyT.bval' hd)
  exact PolyT.ite' (c := fun w : List Bool => w.length = 0) hc (PolyT.const none) hs

theorem ZInstPolyT_pair {α : Type} [Enc α] {a b : α → ℕ} (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => Nat.pair (a x) (b x) := by
  have h : PolyT fun x => if a x < b x then b x * b x + a x else a x * a x + a x + b x := by
    fun_prop
  exact h.congr fun x => rfl

theorem ZInstPolyT_edge {α : Type} [Enc α] {t : α → LECT} {i : α → ℕ} (ht : PolyT t)
    (hi : PolyT i) : PolyT fun a => zEdge (t a) (i a) := by
  unfold zEdge
  fun_prop

theorem ZInstPolyT_zHash {α : Type} [Enc α] {t : α → LECT} {r r' : α → List ℕ} {x : α → ℕ}
    (ht : PolyT t) (hr : PolyT r) (hr' : PolyT r') (hx : PolyT x) :
    PolyT fun a => zHash (t a) (r a) (r' a) (x a) :=
  zHash_polyT.comp (g := fun a => ((t a, r a, r' a), x a)) (by fun_prop)

theorem ZInstPolyT_zm {α : Type} [Enc α] {t : α → LECT} (ht : PolyT t) :
    PolyT fun a => zm (t a) :=
  zm_unary.poly.comp ht

theorem ZInstPolyT_zW {α : Type} [Enc α] {t : α → LECT} (ht : PolyT t) :
    PolyT fun a => zW (t a) := by
  unfold zW
  fun_prop

theorem ZInstPolyT_zMw {α : Type} [Enc α] {t : α → LECT} (ht : PolyT t) :
    PolyT fun a => zMw (t a) := by
  have h1 := ZInstPolyT_zm ht
  have h2 := ZInstPolyT_zW ht
  unfold zMw
  fun_prop

theorem ZInstPolyT_zR {α : Type} [Enc α] {t : α → LECT} {r : α → List ℕ} (ht : PolyT t)
    (hr : PolyT r) : PolyT fun a => zR (t a) (zEs (r a)) :=
  zR_unary.poly.comp (g := fun a => (t a, r a)) (by fun_prop)

theorem ZInstPolyT_zS4 {α : Type} [Enc α] {t : α → LECT} {r : α → List ℕ} (ht : PolyT t)
    (hr : PolyT r) : PolyT fun a => zS4 (t a) (zEs (r a)) :=
  zS4_unary.poly.comp (g := fun a => (t a, r a)) (by fun_prop)

theorem ZInstPolyT_zBase {α : Type} [Enc α] {t : α → LECT} {r : α → List ℕ} (ht : PolyT t)
    (hr : PolyT r) : PolyT fun a => zBase (t a) (r a) := by
  have h1 := ZInstPolyT_zMw ht
  have h2 := ZInstPolyT_zm ht
  have h3 := ZInstPolyT_zS4 ht hr
  unfold zBase
  fun_prop

theorem ZInstPolyT_cand {α : Type} [Enc α] {t : α → LECT} {r : α → List ℕ} (ht : PolyT t)
    (hr : PolyT r) : PolyT fun p : α × ℕ =>
      (if zBase (t p.1) (r p.1) ≤ p.2 ∧ p.2 < zBase (t p.1) (r p.1) + zMw (t p.1) then
        some (p.2 - zBase (t p.1) (r p.1)) else none : Option ℕ) := by
  have hB : PolyT fun p : α × ℕ => zBase (t p.1) (r p.1) :=
    (ZInstPolyT_zBase ht hr).comp (g := Prod.fst) (by fun_prop)
  have hM : PolyT fun p : α × ℕ => zMw (t p.1) :=
    (ZInstPolyT_zMw ht).comp (g := Prod.fst) (by fun_prop)
  have hc1 : PolyT fun p : α × ℕ => decide (zBase (t p.1) (r p.1) ≤ p.2) :=
    PolyT.decide_le hB (by fun_prop)
  have hc2 : PolyT fun p : α × ℕ => decide (p.2 < zBase (t p.1) (r p.1) + zMw (t p.1)) :=
    PolyT.decide_lt (by fun_prop) (PolyT.add hB hM)
  have hc : PolyT fun p : α × ℕ => decide (zBase (t p.1) (r p.1) ≤ p.2 ∧
      p.2 < zBase (t p.1) (r p.1) + zMw (t p.1)) :=
    PolyT.decide_and hc1 hc2
  have hs : PolyT fun p : α × ℕ => (some (p.2 - zBase (t p.1) (r p.1)) : Option ℕ) :=
    PolyT.some' (PolyT.sub (by fun_prop) hB)
  exact PolyT.ite' hc hs (PolyT.const none)

theorem ZInstPolyT_entryList {α : Type} [Enc α] {t : α → LECT} {r r' : α → List ℕ} {i : α → ℕ}
    (ht : PolyT t) (hr : PolyT r) (hr' : PolyT r') (hi : PolyT i) :
    PolyT fun a => (zEdge (t a) (i a)).2.2.filterMap fun e =>
      if zHash (t a) (r a) (r' a) (Nat.pair (zEdge (t a) (i a)).1 e.1) =
          zHash (t a) (r a) (r' a) (Nat.pair (zEdge (t a) (i a)).2.1 e.1)
      then none
      else some ([zR (t a) (zEs (r a)) + i a,
        zHash (t a) (r a) (r' a) (Nat.pair (zEdge (t a) (i a)).1 e.1),
        zHash (t a) (r a) (r' a) (Nat.pair (zEdge (t a) (i a)).2.1 e.1)], zMw (t a) + e.2) := by
  have hE : PolyT fun a => zEdge (t a) (i a) := ZInstPolyT_edge ht hi
  have hL : PolyT fun a => (zEdge (t a) (i a)).2.2 := by fun_prop
  have hU : PolyT fun a => (zEdge (t a) (i a)).1 := by fun_prop
  have hV : PolyT fun a => (zEdge (t a) (i a)).2.1 := by fun_prop
  have hTp : PolyT fun p : α × (ℕ × ℕ) => t p.1 := ht.comp (g := Prod.fst) (by fun_prop)
  have hRp : PolyT fun p : α × (ℕ × ℕ) => r p.1 := hr.comp (g := Prod.fst) (by fun_prop)
  have hR'p : PolyT fun p : α × (ℕ × ℕ) => r' p.1 := hr'.comp (g := Prod.fst) (by fun_prop)
  have hIp : PolyT fun p : α × (ℕ × ℕ) => i p.1 := hi.comp (g := Prod.fst) (by fun_prop)
  have hUp : PolyT fun p : α × (ℕ × ℕ) => (zEdge (t p.1) (i p.1)).1 :=
    hU.comp (g := Prod.fst) (by fun_prop)
  have hVp : PolyT fun p : α × (ℕ × ℕ) => (zEdge (t p.1) (i p.1)).2.1 :=
    hV.comp (g := Prod.fst) (by fun_prop)
  have hPu : PolyT fun p : α × (ℕ × ℕ) => Nat.pair (zEdge (t p.1) (i p.1)).1 p.2.1 :=
    ZInstPolyT_pair hUp (by fun_prop)
  have hPv : PolyT fun p : α × (ℕ × ℕ) => Nat.pair (zEdge (t p.1) (i p.1)).2.1 p.2.1 :=
    ZInstPolyT_pair hVp (by fun_prop)
  have hH1 : PolyT fun p : α × (ℕ × ℕ) =>
      zHash (t p.1) (r p.1) (r' p.1) (Nat.pair (zEdge (t p.1) (i p.1)).1 p.2.1) :=
    ZInstPolyT_zHash hTp hRp hR'p hPu
  have hH2 : PolyT fun p : α × (ℕ × ℕ) =>
      zHash (t p.1) (r p.1) (r' p.1) (Nat.pair (zEdge (t p.1) (i p.1)).2.1 p.2.1) :=
    ZInstPolyT_zHash hTp hRp hR'p hPv
  have hD : PolyT fun p : α × (ℕ × ℕ) =>
      decide (zHash (t p.1) (r p.1) (r' p.1) (Nat.pair (zEdge (t p.1) (i p.1)).1 p.2.1) =
        zHash (t p.1) (r p.1) (r' p.1) (Nat.pair (zEdge (t p.1) (i p.1)).2.1 p.2.1)) :=
    PolyT.decide_eq hH1 hH2
  have hW : PolyT fun p : α × (ℕ × ℕ) => zMw (t p.1) + p.2.2 :=
    PolyT.add (ZInstPolyT_zMw hTp) (by fun_prop)
  have hRi : PolyT fun p : α × (ℕ × ℕ) => zR (t p.1) (zEs (r p.1)) + i p.1 :=
    PolyT.add (ZInstPolyT_zR hTp hRp) hIp
  have hLst : PolyT fun p : α × (ℕ × ℕ) =>
      [zR (t p.1) (zEs (r p.1)) + i p.1,
        zHash (t p.1) (r p.1) (r' p.1) (Nat.pair (zEdge (t p.1) (i p.1)).1 p.2.1),
        zHash (t p.1) (r p.1) (r' p.1) (Nat.pair (zEdge (t p.1) (i p.1)).2.1 p.2.1)] :=
    PolyT.cons' hRi (PolyT.cons' hH1 (PolyT.cons' hH2 (PolyT.const ([] : List ℕ))))
  have hF : PolyT fun p : α × (ℕ × ℕ) =>
      (if zHash (t p.1) (r p.1) (r' p.1) (Nat.pair (zEdge (t p.1) (i p.1)).1 p.2.1) =
          zHash (t p.1) (r p.1) (r' p.1) (Nat.pair (zEdge (t p.1) (i p.1)).2.1 p.2.1)
        then none
        else some (([zR (t p.1) (zEs (r p.1)) + i p.1,
          zHash (t p.1) (r p.1) (r' p.1) (Nat.pair (zEdge (t p.1) (i p.1)).1 p.2.1),
          zHash (t p.1) (r p.1) (r' p.1) (Nat.pair (zEdge (t p.1) (i p.1)).2.1 p.2.1)] ,
          zMw (t p.1) + p.2.2)) : Option (List ℕ × ℕ)) :=
    PolyT.ite' hD (PolyT.const none) (PolyT.some' (PolyT.prodMk hLst hW))
  exact PolyT.filterMap (f := fun (a : α) (e : ℕ × ℕ) =>
      if zHash (t a) (r a) (r' a) (Nat.pair (zEdge (t a) (i a)).1 e.1) =
          zHash (t a) (r a) (r' a) (Nat.pair (zEdge (t a) (i a)).2.1 e.1)
      then none
      else some ([zR (t a) (zEs (r a)) + i a,
        zHash (t a) (r a) (r' a) (Nat.pair (zEdge (t a) (i a)).1 e.1),
        zHash (t a) (r a) (r' a) (Nat.pair (zEdge (t a) (i a)).2.1 e.1)], zMw (t a) + e.2))
    hF hL

theorem ZInstPolyT_flatRange {α γ : Type} [Enc α] [Enc γ] {n : α → ℕ} (hn : Unary n)
    {F : α → ℕ → List γ} (hF : PolyT fun p : α × ℕ => F p.1 p.2) :
    PolyT fun a => (List.range (n a)).flatMap (F a) :=
  PolyT.flatMap hF (PolyT.range hn)

/-- The per-edge part of `zEntrySets`: the sets of the entries of edge `i` with `h(u,c) ≠ h(v,c)`. -/
def ZInstPolyT_F (t : LECT) (r r' : List ℕ) (i : ℕ) : List (List ℕ × ℕ) :=
  (zEdge t i).2.2.filterMap fun e =>
    if zHash t r r' (Nat.pair (zEdge t i).1 e.1) = zHash t r r' (Nat.pair (zEdge t i).2.1 e.1)
    then none
    else some ([zR t (zEs r) + i, zHash t r r' (Nat.pair (zEdge t i).1 e.1),
      zHash t r r' (Nat.pair (zEdge t i).2.1 e.1)], zMw t + e.2)

theorem ZInstPolyT_entrySets_eq (t : LECT) (r r' : List ℕ) :
    zEntrySets t r r' = (List.range (zm t)).flatMap (ZInstPolyT_F t r r') := rfl

theorem ZInstPolyT_entries {α : Type} [Enc α] {t : α → LECT} {r r' : α → List ℕ}
    (ht : PolyT t) (hr : PolyT r) (hr' : PolyT r') :
    PolyT fun a => zEntrySets (t a) (r a) (r' a) := by
  have hU : Unary fun a => zm (t a) := zm_unary.comp ht
  have hi : PolyT fun p : α × ℕ => p.2 := by fun_prop
  have ht' : PolyT fun p : α × ℕ => t p.1 := ht.comp (g := Prod.fst) (by fun_prop)
  have hr1 : PolyT fun p : α × ℕ => r p.1 := hr.comp (g := Prod.fst) (by fun_prop)
  have hr2 : PolyT fun p : α × ℕ => r' p.1 := hr'.comp (g := Prod.fst) (by fun_prop)
  have hf : PolyT fun p : α × ℕ => ZInstPolyT_F (t p.1) (r p.1) (r' p.1) p.2 := by
    unfold ZInstPolyT_F
    exact ZInstPolyT_entryList ht' hr1 hr2 hi
  show PolyT fun a => (List.range (zm (t a))).flatMap (ZInstPolyT_F (t a) (r a) (r' a))
  exact ZInstPolyT_flatRange (F := fun (a : α) (i : ℕ) => ZInstPolyT_F (t a) (r a) (r' a) i) hU hf

theorem ZInstPolyT_pairs {α : Type} [Enc α] {t : α → LECT} {r : α → List ℕ}
    (ht : PolyT t) (hr : PolyT r) : PolyT fun a => zPairSets (t a) (r a) := by
  unfold zPairSets
  have hRU : Unary fun a => zR (t a) (zEs (r a)) :=
    zR_unary.comp (h := fun a => (t a, r a)) (by fun_prop)
  have hSU : Unary fun a => zS4 (t a) (zEs (r a)) :=
    zS4_unary.comp (h := fun a => (t a, r a)) (by fun_prop)
  have hSp : Unary fun p : α × ℕ => zS4 (t p.1) (zEs (r p.1)) :=
    hSU.comp (h := Prod.fst) (by fun_prop)
  have hR3 : PolyT fun q : (α × ℕ) × ℕ => zR (t q.1.1) (zEs (r q.1.1)) :=
    (ZInstPolyT_zR ht hr).comp (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop)
  have hm3 : PolyT fun q : (α × ℕ) × ℕ => zm (t q.1.1) :=
    (ZInstPolyT_zm ht).comp (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop)
  have hM3 : PolyT fun q : (α × ℕ) × ℕ => zMw (t q.1.1) :=
    (ZInstPolyT_zMw ht).comp (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop)
  have hA : PolyT fun q : (α × ℕ) × ℕ => q.1.2 := by fun_prop
  have hQ : PolyT fun q : (α × ℕ) × ℕ => q.2 := by fun_prop
  have hB : PolyT fun q : (α × ℕ) × ℕ => zR (t q.1.1) (zEs (r q.1.1)) + zm (t q.1.1) + q.2 :=
    PolyT.add (PolyT.add hR3 hm3) hQ
  have hL : PolyT fun q : (α × ℕ) × ℕ =>
      [q.1.2, zR (t q.1.1) (zEs (r q.1.1)) + zm (t q.1.1) + q.2] :=
    PolyT.cons' hA (PolyT.cons' hB (PolyT.const ([] : List ℕ)))
  have hmap : PolyT fun q : (α × ℕ) × ℕ =>
      ([q.1.2, zR (t q.1.1) (zEs (r q.1.1)) + zm (t q.1.1) + q.2], zMw (t q.1.1)) :=
    PolyT.prodMk hL hM3
  have hin : PolyT fun p : α × ℕ => (List.range (zS4 (t p.1) (zEs (r p.1)))).map
      fun l => ([p.2, zR (t p.1) (zEs (r p.1)) + zm (t p.1) + l], zMw (t p.1)) :=
    PolyT.map (f := fun (p : α × ℕ) (l : ℕ) =>
      ([p.2, zR (t p.1) (zEs (r p.1)) + zm (t p.1) + l], zMw (t p.1))) hmap (PolyT.range hSp)
  exact ZInstPolyT_flatRange (F := fun (a : α) (j : ℕ) => (List.range (zS4 (t a) (zEs (r a)))).map
      fun l => ([j, zR (t a) (zEs (r a)) + zm (t a) + l], zMw (t a))) hRU hin

theorem ZInstPolyT_pads {α : Type} [Enc α] {t : α → LECT} {r : α → List ℕ}
    (ht : PolyT t) (hr : PolyT r) : PolyT fun a => zPadSets (t a) (r a) := by
  unfold zPadSets
  have hp : PolyT fun p : α × ℕ =>
      ([zR (t p.1) (zEs (r p.1)) + zm (t p.1) + zS4 (t p.1) (zEs (r p.1)) + p.2], (0 : ℕ)) := by
    have h1 := (ZInstPolyT_zR ht hr).comp (g := Prod.fst) (by fun_prop : PolyT fun p : α × ℕ => p.1)
    have h2 := (ZInstPolyT_zm ht).comp (g := Prod.fst) (by fun_prop : PolyT fun p : α × ℕ => p.1)
    have h3 := (ZInstPolyT_zS4 ht hr).comp (g := Prod.fst) (by fun_prop : PolyT fun p : α × ℕ => p.1)
    fun_prop
  exact PolyT.map (f := fun (a : α) (k : ℕ) =>
      ([zR (t a) (zEs (r a)) + zm (t a) + zS4 (t a) (zEs (r a)) + k], (0 : ℕ)))
    hp (PolyT.const _)

theorem ZInstPolyT_all {α : Type} [Enc α] {t : α → LECT} {r r' : α → List ℕ}
    (ht : PolyT t) (hr : PolyT r) (hr' : PolyT r') :
    PolyT fun a => zAll (t a) (r a) (r' a) :=
  PolyT.append (PolyT.append (ZInstPolyT_entries ht hr hr') (ZInstPolyT_pairs ht hr))
    (ZInstPolyT_pads ht hr)

theorem ZInstPolyT_nats {α : Type} [Enc α] {t : α → LECT} {r r' : α → List ℕ}
    (ht : PolyT t) (hr : PolyT r) (hr' : PolyT r') :
    PolyT fun a => (zInst (t a) (r a) (r' a)).nats := by
  have hA := ZInstPolyT_all ht hr hr'
  have hS : PolyT fun a => (zAll (t a) (r a) (r' a)).map Prod.fst :=
    PolyT.map (f := fun _ (p : List ℕ × ℕ) => p.1) (by fun_prop) hA
  have hWt : PolyT fun a => (zAll (t a) (r a) (r' a)).map Prod.snd :=
    PolyT.map (f := fun _ (p : List ℕ × ℕ) => p.2) (by fun_prop) hA
  have hFl : PolyT fun a => (((zAll (t a) (r a) (r' a)).map Prod.fst).map
      fun F : List ℕ => F.length :: F).flatten :=
    PolyT.flatten (PolyT.map (f := fun _ (F : List ℕ) => F.length :: F) (by fun_prop) hS)
  have hLen : PolyT fun a => ((zAll (t a) (r a) (r' a)).map Prod.fst).length := PolyT.length hS
  have hN : PolyT fun a => zN (t a) (r a) :=
    PolyT.add (PolyT.add (PolyT.add (ZInstPolyT_zR ht hr) (ZInstPolyT_zm ht))
      (ZInstPolyT_zS4 ht hr)) (PolyT.const zPad)
  have hW : PolyT fun a => zMw (t a) + zW (t a) :=
    PolyT.add (ZInstPolyT_zMw ht) (ZInstPolyT_zW ht)
  have hHead : PolyT fun a => [zN (t a) (r a), zMw (t a) + zW (t a),
      ((zAll (t a) (r a) (r' a)).map Prod.fst).length] :=
    PolyT.cons' hN (PolyT.cons' hW (PolyT.cons' hLen (PolyT.const ([] : List ℕ))))
  exact PolyT.append (PolyT.append hHead hFl) hWt

theorem zEnc_polyT : PolyT zEnc := by
  have h := encNats_polyT.comp (ZInstPolyT_nats (α := ZI) (t := fun z => z.1.1)
    (r := fun z => z.1.2) (r' := fun z => z.2) (by fun_prop) (by fun_prop) (by fun_prop))
  unfold zEnc
  exact h

theorem zCandF_polyT : PolyT zCandF := by
  have hO : PolyT fun p : ZI × List Bool => decOpt p.2 :=
    decOpt_polyT.comp (g := fun p : ZI × List Bool => p.2) (by fun_prop)
  have hT : PolyT fun p : ZI × List Bool => p.1.1.1 := by fun_prop
  have hR : PolyT fun p : ZI × List Bool => p.1.1.2 := by fun_prop
  have hC := ZInstPolyT_cand (α := ZI × List Bool) hT hR
  have h := PolyT.optionElim (o := fun p : ZI × List Bool => decOpt p.2)
    (d := fun _ : ZI × List Bool => (none : Option ℕ)) hO (PolyT.const none)
    (f := fun (p : ZI × List Bool) (v : ℕ) => (if zBase p.1.1.1 p.1.1.2 ≤ v ∧
      v < zBase p.1.1.1 p.1.1.2 + zMw p.1.1.1 then some (v - zBase p.1.1.1 p.1.1.2)
      else none : Option ℕ)) hC
  unfold zCandF zCand
  exact h

end RingCSP.Zamir
