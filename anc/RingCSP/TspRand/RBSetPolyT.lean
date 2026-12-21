module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RDomPolyT

@[expose] public section

namespace RingCSP.TspRand

open Finset Groundwork Groundwork.PolyT RingCSPSpecCont RingCSP.Cont RingCSP.ContSp RingCSP.Cont.TM

variable {α : Type} [Enc α] {T : α → DigT} {R : α → List ℕ}

/-- The guess of block `(p, q)` is polynomial-time (template: `TMEv_rAt_polyT`). -/
theorem RBSetPolyT_rgAt {z p q : α → ℕ} (hz : PolyT z) (hR : PolyT R) (hp : PolyT p)
    (hq : PolyT q) : PolyT fun x => rgAt (z x) (R x) (p x) (q x) := by
  unfold rgAt
  fun_prop

/-- The value of block `b` under `Φ` (template: `TMEv_bVal_polyT`). -/
theorem RBSetPolyT_bVal {Φ : α → ℕ → ℕ} (hT : PolyT T) (hn : Unary fun x => (T x).1)
    (hR : PolyT R) (hΦ : PolyT fun p : α × ℕ => Φ p.1 p.2) {b : α → ℕ × ℕ} (hb : PolyT b) :
    PolyT fun x => rBVal (toDig (T x)) (R x) (Φ x) (b x) := by
  have hO := rOff_polyT hT hn hR hb
  have hf : PolyT fun p : α × ℕ => Φ p.1 (rOff (toDig (T p.1)) (R p.1) (b p.1) + p.2) :=
    hΦ.comp (g := fun p : α × ℕ => (p.1, rOff (toDig (T p.1)) (R p.1) (b p.1) + p.2))
      (prodMk (by fun_prop) (add (hO.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
        (by fun_prop)))
  unfold rBVal
  exact TMEv_ofBitsL_polyT (PolyT.map hf (PolyT.range (rBits_unary hT hn hR hb)))

/-- The main statement for a general `Φ` (template: `TMEv_bSet_polyT`). -/
theorem RBSetPolyT_main {Φ : α → ℕ → ℕ} (hT : PolyT T) (hn : Unary fun x => (T x).1)
    (hR : PolyT R) (hΦ : PolyT fun p : α × ℕ => Φ p.1 p.2) {b : α → ℕ × ℕ} (hb : PolyT b) :
    PolyT fun x => rBSet (toDig (T x)) (R x) (Φ x) (b x) := by
  have hD : PolyT fun x => rDom (toDig (T x)) (b x).1 (b x).2 :=
    rDom_polyT hT hn (p := fun x => (b x).1) (q := fun x => (b x).2) (by fun_prop) (by fun_prop)
  have hE : Unary fun x => (rDom (toDig (T x)) (b x).1 (b x).2).length := Unary.of_length hD
  have hk : PolyT fun x => rgAt (tZ (T x).1) (R x) (b x).1 (b x).2 :=
    RBSetPolyT_rgAt (TMEv_tZ_unary hn).poly hR (by fun_prop) (by fun_prop)
  have hC : PolyT fun x => Nat.choose (rDom (toDig (T x)) (b x).1 (b x).2).length
      (rgAt (tZ (T x).1) (R x) (b x).1 (b x).2) := TMEv_choose_polyT hE hk
  have hV := RBSetPolyT_bVal (Φ := Φ) hT hn hR hΦ hb
  have hU : PolyT fun x => unrankSub (rDom (toDig (T x)) (b x).1 (b x).2).length
      (min (rgAt (tZ (T x).1) (R x) (b x).1 (b x).2)
        (rDom (toDig (T x)) (b x).1 (b x).2).length)
      (rBVal (toDig (T x)) (R x) (Φ x) (b x)) :=
    TMEv_unrank_polyT hE hE.poly (Unary.of_le hE (min' hk hE.poly) fun _ => min_le_right _ _) hV
      fun _ => le_rfl
  have hD' : PolyT fun p : α × ℕ => (rDom (toDig (T p.1)) (b p.1).1 (b p.1).2).getD p.2 (0, false) :=
    PolyT.getD (hD.comp (g := fun p : α × ℕ => p.1) (by fun_prop)) (by fun_prop) (by fun_prop)
  have hG : PolyT fun x => (unrankSub (rDom (toDig (T x)) (b x).1 (b x).2).length
      (min (rgAt (tZ (T x).1) (R x) (b x).1 (b x).2)
        (rDom (toDig (T x)) (b x).1 (b x).2).length)
      (rBVal (toDig (T x)) (R x) (Φ x) (b x))).map
        (fun i => (rDom (toDig (T x)) (b x).1 (b x).2).getD i (0, false)) :=
    PolyT.map hD' hU
  have h := ite' (decide_lt hV hC) (some' hG) (const none)
  refine h.congr fun x => ?_
  unfold rBSet
  simp only [show ∀ t : DigT, (toDig t).n = t.1 from fun _ => rfl]
  split_ifs with h1
  · have h2 : rgAt (tZ (T x).1) (R x) (b x).1 (b x).2 ≤
        (rDom (toDig (T x)) (b x).1 (b x).2).length := by
      by_contra hc
      have h0 := Nat.choose_eq_zero_of_lt (n := (rDom (toDig (T x)) (b x).1 (b x).2).length)
        (k := rgAt (tZ (T x).1) (R x) (b x).1 (b x).2) (by omega)
      omega
    rw [min_eq_left h2]
  · rfl

theorem rScope_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    {h : α → ℕ} (hh : PolyT h) : PolyT fun x => rScope (toDig (T x)) (R x) (h x) := by
  have hL : PolyT fun x => rBList (tZ (T x).1) := rBList_polyT (TMEv_tZ_unary hn)
  have hB : Unary fun y : α × (ℕ × ℕ) => rBits (toDig (T y.1)) (R y.1) y.2 :=
    rBits_unary (T := fun y : α × (ℕ × ℕ) => T y.1) (R := fun y => R y.1) (b := fun y => y.2)
      (by fun_prop) (hn.comp (h := fun y : α × (ℕ × ℕ) => y.1) (by fun_prop)) (by fun_prop)
      (by fun_prop)
  have hO : PolyT fun y : α × (ℕ × ℕ) => rOff (toDig (T y.1)) (R y.1) y.2 :=
    rOff_polyT (T := fun y : α × (ℕ × ℕ) => T y.1) (R := fun y => R y.1) (b := fun y => y.2)
      (by fun_prop) (hn.comp (h := fun y : α × (ℕ × ℕ) => y.1) (by fun_prop)) (by fun_prop)
      (by fun_prop)
  have hF : PolyT fun q : (α × (ℕ × ℕ)) × ℕ => rOff (toDig (T q.1.1)) (R q.1.1) q.1.2 + q.2 :=
    add (hO.comp (g := fun q : (α × (ℕ × ℕ)) × ℕ => q.1) (by fun_prop)) (by fun_prop)
  unfold rScope rScBlocks
  refine PolyT.flatMap (PolyT.map hF (PolyT.range hB)) ?_
  exact PolyT.filter (by fun_prop) hL

theorem rBSet_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    {S V : α → List ℕ} (hS : PolyT S) (hV : PolyT V) {b : α → ℕ × ℕ} (hb : PolyT b) :
    PolyT fun x => rBSet (toDig (T x)) (R x) (fun y => (V x).getD ((S x).idxOf y) 0) (b x) := by
  have hI : PolyT fun p : α × ℕ => (S p.1).idxOf p.2 :=
    PolyT.idxOf (b := fun p : α × ℕ => p.2) (l := fun p : α × ℕ => S p.1) (by fun_prop)
      (hS.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
  have hΦ : PolyT fun p : α × ℕ => (V p.1).getD ((S p.1).idxOf p.2) 0 :=
    PolyT.getD (hV.comp (g := fun p : α × ℕ => p.1) (by fun_prop)) hI (by fun_prop)
  exact RBSetPolyT_main (Φ := fun x y => (V x).getD ((S x).idxOf y) 0) hT hn hR hΦ hb

end RingCSP.TspRand
