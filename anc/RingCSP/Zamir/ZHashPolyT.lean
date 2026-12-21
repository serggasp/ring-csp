module

public import RingCSP.Zamir.ZParamPolyT

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

variable {α : Type} [Enc α]

/-! ### Private helpers (prefix `ZHashPolyT_`) -/

theorem ZHashPolyT_two_pow_size (n : ℕ) : 2 ^ Nat.size n ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos (Nat.size n) with h | h
  · rw [h]
    simp
  · have h1 : ¬ n < 2 ^ (Nat.size n - 1) := fun hl => by
      have := Nat.size_le.2 hl
      omega
    have h2 : 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h3 : 2 ^ (Nat.size n - 1) ≤ n := not_lt.1 h1
    rw [h2]
    omega

theorem ZHashPolyT_four_pow_size (m : ℕ) : 4 ^ zEm m ≤ (4 * m + 1) * (4 * m + 1) := by
  unfold zEm
  have h := ZHashPolyT_two_pow_size (2 * m)
  have h4 : 4 ^ Nat.size (2 * m) = 2 ^ Nat.size (2 * m) * 2 ^ Nat.size (2 * m) := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem ZHashPolyT_cell_unary {β : Type} [Enc β] {t : β → LECT} {e : β → ℕ}
    (ht : PolyT t) (he : PolyT e) : Unary fun x => zCell (t x) (e x) := by
  have hE : Unary fun x => zEm (zm (t x)) := Unary.comp zEm_unary ht
  have hmin : PolyT fun x => min (e x) (zEm (zm (t x))) := PolyT.min' he hE.poly
  have hexp : Unary fun x => min (e x) (zEm (zm (t x))) :=
    Unary.of_le hE hmin fun x => min_le_right _ _
  have hpow : PolyT fun x => zCell (t x) (e x) := by
    unfold zCell
    exact PolyT.pow_unary (PolyT.const 4) hexp
  have h1 : Unary fun x => 4 * zm (t x) + 1 :=
    Unary.add (Unary.mul (Unary.const 4) (Unary.comp zm_unary ht)) (Unary.const 1)
  refine Unary.of_le (Unary.mul h1 h1) hpow fun x => ?_
  unfold zCell
  have hle : 4 ^ min (e x) (zEm (zm (t x))) ≤ 4 ^ zEm (zm (t x)) :=
    Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
  exact hle.trans (ZHashPolyT_four_pow_size (zm (t x)))

theorem zCell_unary : Unary fun x : LECT × ℕ => zCell x.1 x.2 :=
  ZHashPolyT_cell_unary (t := fun x : LECT × ℕ => x.1) (e := fun x : LECT × ℕ => x.2)
    (by fun_prop) (by fun_prop)

theorem zQ_unary : Unary fun x : LECT × ℕ => zQ x.1 x.2 := by
  have hX : Unary fun x : LECT × ℕ => zCell x.1 x.2 * zL2m (zm x.1) + 2 :=
    Unary.add (Unary.mul zCell_unary
      (Unary.comp (h := fun x : LECT × ℕ => x.1) zL2m_unary (by fun_prop))) (Unary.const 2)
  unfold zQ
  exact primeIn_unary hX

/-- The block size, as a polynomial-time function of its arguments. -/
theorem ZHashPolyT_zCell {β : Type} [Enc β] {t : β → LECT} {e : β → ℕ} (ht : PolyT t)
    (he : PolyT e) : PolyT fun x => zCell (t x) (e x) :=
  PolyT.comp₂ zCell_unary.poly ht he

/-- The prime of a bucket, as a polynomial-time function of its arguments. -/
theorem ZHashPolyT_zQ {β : Type} [Enc β] {t : β → LECT} {e : β → ℕ} (ht : PolyT t)
    (he : PolyT e) : PolyT fun x => zQ (t x) (e x) :=
  PolyT.comp₂ zQ_unary.poly ht he

theorem ZHashPolyT_zK2m_polyT : PolyT zK2m := by
  unfold zK2m
  fun_prop

theorem ZHashPolyT_zLev1 {β : Type} [Enc β] {t : β → LECT} {r : β → List ℕ} {z : β → ℕ}
    (ht : PolyT t) (hr : PolyT r) (hz : PolyT z) : PolyT fun x => zLev1 (t x) (r x) (z x) := by
  have hP1 : PolyT fun x => zP1 (t x) := zP1_polyT.comp ht
  have hK : PolyT fun x => zK2m (zm (t x)) := ZHashPolyT_zK2m_polyT.comp (zm_unary.poly.comp ht)
  have hL : Unary fun x => zL (t x) := Unary.comp zL_unary ht
  have hpoly : PolyT fun x => polyHash (zP1 (t x)) ((r x).getD 0 0) (z x) (zL (t x)) :=
    polyHash_polyT hP1 (PolyT.getD hr (PolyT.const 0) (PolyT.const 0)) hz hL
  exact mulHash_polyT hP1 hK (PolyT.getD hr (PolyT.const 1) (PolyT.const 0)) hpoly

theorem ZHashPolyT_zBucket {β : Type} [Enc β] {t : β → LECT} {r : β → List ℕ} {y : β → ℕ}
    (ht : PolyT t) (hr : PolyT r) (hy : PolyT y) :
    PolyT fun x => zBucket (t x) (r x) (y x) :=
  mulHash_polyT (zP1_polyT.comp ht) (zBm_unary.poly.comp ht)
    (PolyT.getD hr (PolyT.const 2) (PolyT.const 0)) hy

theorem ZHashPolyT_zOff {β : Type} [Enc β] {t : β → LECT} {es : β → List ℕ} {i : β → ℕ}
    (ht : PolyT t) (hes : PolyT es) (hi : PolyT i) : PolyT fun x => zOff (t x) (es x) (i x) := by
  have hf : PolyT fun p : β × ℕ => zCell (t p.1) p.2 :=
    ZHashPolyT_zCell (t := fun p : β × ℕ => t p.1) (e := fun p : β × ℕ => p.2)
      (by fun_prop) (by fun_prop)
  have hmap : PolyT fun x => ((es x).take (i x)).map (zCell (t x)) :=
    PolyT.map (f := fun x e => zCell (t x) e) hf (PolyT.take hi hes)
  exact PolyT.sum hmap

theorem ZHashPolyT_inner {β : Type} [Enc β] {t : β → LECT} {r' : β → List ℕ} {y i e : β → ℕ}
    (ht : PolyT t) (hr' : PolyT r') (hy : PolyT y) (hi : PolyT i) (he : PolyT e) :
    PolyT fun x => mulHash (zQ (t x) (e x)) (zCell (t x) (e x)) ((r' x).getD (2 * i x + 1) 0)
      (polyHash (zQ (t x) (e x)) ((r' x).getD (2 * i x) 0) (y x) (zL2m (zm (t x)))) := by
  have hq : PolyT fun x => zQ (t x) (e x) := ZHashPolyT_zQ ht he
  have hc : PolyT fun x => zCell (t x) (e x) := ZHashPolyT_zCell ht he
  have h2i : PolyT fun x => 2 * i x := PolyT.mul (PolyT.const 2) hi
  have ha : PolyT fun x => (r' x).getD (2 * i x) 0 :=
    PolyT.getD hr' h2i (PolyT.const 0)
  have hb : PolyT fun x => (r' x).getD (2 * i x + 1) 0 :=
    PolyT.getD hr' (PolyT.add h2i (PolyT.const 1)) (PolyT.const 0)
  have hL : Unary fun x => zL2m (zm (t x)) := Unary.comp zL2m_unary ht
  have hp : PolyT fun x => polyHash (zQ (t x) (e x)) ((r' x).getD (2 * i x) 0) (y x)
      (zL2m (zm (t x))) := polyHash_polyT hq ha hy hL
  exact mulHash_polyT hq hc hb hp

theorem ZHashPolyT_zHash {β : Type} [Enc β] {t : β → LECT} {r r' : β → List ℕ} {z : β → ℕ}
    (ht : PolyT t) (hr : PolyT r) (hr' : PolyT r') (hz : PolyT z) :
    PolyT fun x => zHash (t x) (r x) (r' x) (z x) := by
  have hy : PolyT fun x => zLev1 (t x) (r x) (z x) := ZHashPolyT_zLev1 ht hr hz
  have hi : PolyT fun x => zBucket (t x) (r x) (zLev1 (t x) (r x) (z x)) :=
    ZHashPolyT_zBucket ht hr hy
  have hes : PolyT fun x => zEs (r x) := by
    unfold zEs
    exact PolyT.drop (PolyT.const 3) hr
  have he : PolyT fun x => (zEs (r x)).getD (zBucket (t x) (r x) (zLev1 (t x) (r x) (z x))) 0 :=
    PolyT.getD hes hi (PolyT.const 0)
  have hin := ZHashPolyT_inner ht hr' hy hi he
  have hO := ZHashPolyT_zOff ht hes hi
  have hm : PolyT fun x => 2 * zm (t x) := PolyT.mul (PolyT.const 2) (zm_unary.poly.comp ht)
  have hsum : PolyT fun x => 2 * zm (t x) + zOff (t x) (zEs (r x))
      (zBucket (t x) (r x) (zLev1 (t x) (r x) (z x))) := PolyT.add hm hO
  exact PolyT.add hsum hin

theorem zHash_polyT :
    PolyT fun x : (LECT × List ℕ × List ℕ) × ℕ => zHash x.1.1 x.1.2.1 x.1.2.2 x.2 :=
  ZHashPolyT_zHash (t := fun x : (LECT × List ℕ × List ℕ) × ℕ => x.1.1)
    (r := fun x : (LECT × List ℕ × List ℕ) × ℕ => x.1.2.1)
    (r' := fun x : (LECT × List ℕ × List ℕ) × ℕ => x.1.2.2)
    (z := fun x : (LECT × List ℕ × List ℕ) × ℕ => x.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

theorem ZHashPolyT_zS4 {β : Type} [Enc β] {t : β → LECT} {es : β → List ℕ} (ht : PolyT t)
    (hes : PolyT es) : PolyT fun x => zS4 (t x) (es x) := by
  unfold zS4
  have hf : PolyT fun p : β × ℕ => zCell (t p.1) p.2 :=
    ZHashPolyT_zCell (t := fun p : β × ℕ => t p.1) (e := fun p : β × ℕ => p.2)
      (by fun_prop) (by fun_prop)
  exact PolyT.sum (PolyT.map (f := fun x e => zCell (t x) e) hf hes)

theorem ZHashPolyT_zS4_unary {β : Type} [Enc β] {t : β → LECT} {es : β → List ℕ}
    (ht : PolyT t) (hes : PolyT es) : Unary fun x => zS4 (t x) (es x) := by
  unfold zS4
  exact Groundwork.Prog.NetE.unary_sum_map (f := fun x e => zCell (t x) e) (l := es)
    (ZHashPolyT_cell_unary (t := fun p : β × ℕ => t p.1) (e := fun p : β × ℕ => p.2)
      (by fun_prop) (by fun_prop))
    hes

theorem zGood_polyT : PolyT fun o : ZO => zGood o.1 o.2 := by
  have hes : PolyT fun o : ZO => zEs o.2 := by
    unfold zEs
    fun_prop
  have hS : PolyT fun o : ZO => zS4 o.1 (zEs o.2) :=
    ZHashPolyT_zS4 (t := fun o : ZO => o.1) (es := fun o : ZO => zEs o.2) (by fun_prop) hes
  have hz : PolyT fun o : ZO => zm o.1 := zm_unary.poly.comp (by fun_prop)
  have hLam : PolyT fun o : ZO => zLamm (zm o.1) := zLamm_polyT.comp hz
  unfold zGood
  exact PolyT.decide_le hS hLam

theorem inB_polyT : PolyT fun o : ZO => inB o.1 o.2 := by
  unfold inB
  have hf : PolyT fun p : ZO × ℕ => [zQ p.1.1 p.2 - 1, zQ p.1.1 p.2 - 1] := by
    have hq : PolyT fun p : ZO × ℕ => zQ p.1.1 p.2 :=
      ZHashPolyT_zQ (t := fun p : ZO × ℕ => p.1.1) (e := fun p : ZO × ℕ => p.2)
        (by fun_prop) (by fun_prop)
    have hs : PolyT fun p : ZO × ℕ => zQ p.1.1 p.2 - 1 := PolyT.sub hq (PolyT.const 1)
    exact PolyT.cons' hs (PolyT.cons' hs (PolyT.const []))
  have hl : PolyT fun o : ZO => zEs o.2 := by
    unfold zEs
    fun_prop
  exact PolyT.flatMap hf hl

theorem zS4_unary : Unary fun o : ZO => zS4 o.1 (zEs o.2) := by
  have hes : PolyT fun o : ZO => zEs o.2 := by
    unfold zEs
    fun_prop
  exact ZHashPolyT_zS4_unary (t := fun o : ZO => o.1) (es := fun o : ZO => zEs o.2)
    (by fun_prop) hes

theorem zR_unary : Unary fun o : ZO => zR o.1 (zEs o.2) := by
  unfold zR
  exact Unary.add (Unary.mul (Unary.const 2)
    (Unary.comp (h := fun o : ZO => o.1) zm_unary (by fun_prop))) zS4_unary

end RingCSP.Zamir
