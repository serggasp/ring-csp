module

public import RingCSP.Group3W.PrepPolyT

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSP.Front RingCSP.Main

theorem wStep_polyT (k : ℕ) : PolyT (wStep k) := by
  have h : PolyT fun y : WNd => spStep k y.1 := (spStep_polyT k).comp (by fun_prop)
  exact PolyT.optionMap (f := fun (y : WNd) (lh : SNode × SNode) =>
    ((lh.1, y.2), (lh.2, y.2))) (by fun_prop) h

theorem wRoot_polyT : PolyT wRoot := by
  have h : PolyT fun p : WIn => spRoot p.1 := spRoot_polyT.comp (by fun_prop)
  exact PolyT.prodMk h (by fun_prop)

private theorem LeafInPolyT_clauseItem (k : ℕ) : PolyT (clauseItem k) := by
  have hs : PolyT fun cl : List (ℕ × Bool) => (cl.map Prod.fst).dedup :=
    PolyT.dedup (PolyT.map (f := fun _ (l : ℕ × Bool) => l.1) (by fun_prop) (by fun_prop))
  have hcnt : PolyT fun cl : List (ℕ × Bool) => 2 ^ min (cl.map Prod.fst).dedup.length k :=
    PolyT.two_pow (Unary.of_le (Unary.const k)
      (PolyT.min' (PolyT.length hs) (by fun_prop)) fun _ => min_le_right _ _)
  have hu : Unary fun cl : List (ℕ × Bool) => 2 ^ min (cl.map Prod.fst).dedup.length k :=
    Unary.of_le (Unary.const (2 ^ k)) hcnt fun _ =>
      Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
  have hv : PolyT fun p : List (ℕ × Bool) × ℕ =>
      RCNF.clauseVal p.1 (p.1.map Prod.fst).dedup p.2 := by
    unfold RCNF.clauseVal
    have hs' : PolyT fun y : (List (ℕ × Bool) × ℕ) × (ℕ × Bool) => (y.1.1.map Prod.fst).dedup :=
      hs.comp (by fun_prop)
    exact PolyT.any (f := fun (p : List (ℕ × Bool) × ℕ) (l : ℕ × Bool) =>
        p.2.testBit ((p.1.map Prod.fst).dedup.idxOf l.1) == l.2)
      (PolyT.beq' (PolyT.testBit (by fun_prop) (PolyT.idxOf (by fun_prop) hs')) (by fun_prop))
      (by fun_prop)
  have htab : PolyT fun cl : List (ℕ × Bool) => clauseTab k cl (cl.map Prod.fst).dedup := by
    unfold clauseTab
    exact PolyT.map (f := fun (cl : List (ℕ × Bool)) (y : ℕ) =>
        if RCNF.clauseVal cl (cl.map Prod.fst).dedup y then (1 : ℤ) else 0)
      (PolyT.ite' (PolyT.decide_eq_true hv) (PolyT.const _) (PolyT.const _)) (PolyT.range hu)
  have := wEnc_polyT.comp (PolyT.prodMk hs htab)
  exact this

theorem wLeafIn_polyT (k : ℕ) : PolyT (wLeafIn k) := by
  have hG : PolyT fun y : WNd => leafG y.1 :=
    (PolyT.comp CountKSatRate.Cert.leafM_polyT (PolyT.id' (α := WNd)).fst.snd).congr fun _ => rfl
  have hm : PolyT fun y : WNd => (leafG y.1).map (clauseItem k) :=
    PolyT.map (f := fun (_ : WNd) cl => clauseItem k cl) (LeafInPolyT_clauseItem k |>.comp (by fun_prop)) hG
  have hw : PolyT fun y : WNd => wLeafH k (leafG y.1) y.2.1 :=
    PolyT.append hm (by fun_prop)
  exact PolyT.prodMk (by fun_prop) hw

end RingCSP.Group3W
