module

public import RingCSP.TspRand.RDefs
public import RingCSP.Cont.TMEvPolyT

@[expose] public section

namespace RingCSP.TspRand

open Finset Groundwork Groundwork.PolyT RingCSPSpecCont RingCSP.Cont RingCSP.ContSp RingCSP.Cont.TM

variable {α : Type} [Enc α] {T : α → DigT} {R : α → List ℕ}

theorem rDom_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) {p q : α → ℕ} (hp : PolyT p)
    (hq : PolyT q) : PolyT fun x => rDom (toDig (T x)) (p x) (q x) := by
  have hA : PolyT fun x => (T x).2.2 := by fun_prop
  have hz : PolyT fun x => tZ (T x).1 := (TMEv_tZ_unary hn).poly
  have hl : PolyT fun x => List.range (T x).2.2.length := PolyT.range (Unary.of_length hA)
  have hg : PolyT fun y : α × ℕ => (T y.1).2.2.getD y.2 (0, 0, 0) := by fun_prop
  have hg1 : PolyT fun y : α × ℕ => ((T y.1).2.2.getD y.2 (0, 0, 0)).1 := PolyT.fst hg
  have hg2 : PolyT fun y : α × ℕ => ((T y.1).2.2.getD y.2 (0, 0, 0)).2.1 :=
    PolyT.fst (PolyT.snd hg)
  have hzn : PolyT fun y : α × ℕ => tZ (T y.1).1 := hz.comp (by fun_prop)
  have hf : PolyT fun y : α × ℕ =>
      decide ((((T y.1).2.2.getD y.2 (0, 0, 0)).1 % tZ (T y.1).1 = p y.1) ∧
        (((T y.1).2.2.getD y.2 (0, 0, 0)).2.1 % tZ (T y.1).1 = q y.1)) :=
    decide_and (decide_eq (PolyT.mod hg1 hzn) (by fun_prop))
      (decide_eq (PolyT.mod hg2 hzn) (by fun_prop))
  have hpair : PolyT fun y : α × ℕ => [(y.2, false), (y.2, true)] := by fun_prop
  unfold rDom
  exact PolyT.flatMap (f := fun x i => [(i, false), (i, true)]) hpair
    (PolyT.filter (f := fun x i => decide ((arcAt (toDig (T x)) i).1 % tZ (toDig (T x)).n = p x ∧
      (arcAt (toDig (T x)) i).2 % tZ (toDig (T x)).n = q x)) hf hl)

theorem rBList_polyT {z : α → ℕ} (hz : Unary z) : PolyT fun x => rBList (z x) := by
  have h2 : PolyT fun y : α × ℕ => List.range (z y.1) := PolyT.range (hz.comp (by fun_prop))
  have h3 : PolyT fun y : (α × ℕ) × ℕ => List.range (z y.1.1) :=
    PolyT.range (hz.comp (by fun_prop))
  have h1 : PolyT fun x => List.range (z x) := PolyT.range hz
  unfold rBList
  fun_prop

private theorem RDomPolyT_blkBits_le (E k : ℕ) : blkBits E k ≤ E :=
  Nat.clog_le_of_le_pow (Nat.choose_le_two_pow E k)

private theorem RDomPolyT_rDom_len_le (P : Digraph) (p q : ℕ) :
    (rDom P p q).length ≤ 2 * P.arcs.length := by
  unfold rDom
  have hlen : ∀ i : ℕ, ([(i, false), (i, true)] : List (ℕ × Bool)).length = 2 := fun i => rfl
  simp only [List.length_flatMap, hlen, List.map_const', List.sum_replicate, smul_eq_mul]
  have hfl := List.length_filter_le (fun i : ℕ => decide ((arcAt P i).1 % tZ P.n = p ∧
    (arcAt P i).2 % tZ P.n = q)) (List.range P.arcs.length)
  rw [List.length_range] at hfl
  omega

private theorem RDomPolyT_rBits_le (P : Digraph) (r : List ℕ) (b : ℕ × ℕ) :
    rBits P r b ≤ 2 * P.arcs.length := by
  unfold rBits
  exact (RDomPolyT_blkBits_le _ _).trans (RDomPolyT_rDom_len_le P b.1 b.2)

private theorem RDomPolyT_bits_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    {b : α → ℕ × ℕ} (hb : PolyT b) : PolyT fun x => rBits (toDig (T x)) (R x) (b x) := by
  have hD : PolyT fun x => rDom (toDig (T x)) (b x).1 (b x).2 :=
    rDom_polyT hT hn (by fun_prop) (by fun_prop)
  have hU : Unary fun x => (rDom (toDig (T x)) (b x).1 (b x).2).length := Unary.of_length hD
  have hk : PolyT fun x => rgAt (tZ (T x).1) (R x) (b x).1 (b x).2 := by
    unfold rgAt
    have hz : PolyT fun x => tZ (T x).1 := (TMEv_tZ_unary hn).poly
    fun_prop
  unfold rBits blkBits
  exact TMEv_clog_polyT (TMEv_choose_polyT hU hk)

theorem rBits_unary (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    {b : α → ℕ × ℕ} (hb : PolyT b) : Unary fun x => rBits (toDig (T x)) (R x) (b x) := by
  have hD : PolyT fun x => rDom (toDig (T x)) (b x).1 (b x).2 :=
    rDom_polyT hT hn (by fun_prop) (by fun_prop)
  have hU : Unary fun x => (rDom (toDig (T x)) (b x).1 (b x).2).length := Unary.of_length hD
  exact Unary.of_le hU (RDomPolyT_bits_polyT hT hn hR hb) fun x => by
    unfold rBits blkBits
    exact RDomPolyT_blkBits_le _ _

theorem rOff_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R)
    {b : α → ℕ × ℕ} (hb : PolyT b) : PolyT fun x => rOff (toDig (T x)) (R x) (b x) := by
  have hz : PolyT fun x => tZ (T x).1 := (TMEv_tZ_unary hn).poly
  have hL : PolyT fun x => rBList (tZ (T x).1) := rBList_polyT (TMEv_tZ_unary hn)
  have hB : PolyT fun y : α × (ℕ × ℕ) => rBits (toDig (T y.1)) (R y.1) y.2 :=
    RDomPolyT_bits_polyT (T := fun y : α × (ℕ × ℕ) => T y.1) (R := fun y => R y.1)
      (b := fun y => y.2) (by fun_prop) (hn.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  have hK : PolyT fun x => (b x).1 * tZ (T x).1 + (b x).2 := by fun_prop
  have hTk : PolyT fun x => (rBList (tZ (T x).1)).take ((b x).1 * tZ (T x).1 + (b x).2) :=
    PolyT.take hK hL
  unfold rOff
  exact sum (PolyT.map (f := fun x e => rBits (toDig (T x)) (R x) e) hB hTk)

theorem rNv_unary (hT : PolyT T) (hn : Unary fun x => (T x).1) (hR : PolyT R) :
    Unary fun x => rNv (toDig (T x)) (R x) := by
  have hL : PolyT fun x => rBList (tZ (T x).1) := rBList_polyT (TMEv_tZ_unary hn)
  have hB : PolyT fun y : α × (ℕ × ℕ) => rBits (toDig (T y.1)) (R y.1) y.2 :=
    RDomPolyT_bits_polyT (T := fun y : α × (ℕ × ℕ) => T y.1) (R := fun y => R y.1)
      (b := fun y => y.2) (by fun_prop) (hn.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  have hS : PolyT fun x => rNv (toDig (T x)) (R x) := by
    unfold rNv
    exact sum (PolyT.map (f := fun x e => rBits (toDig (T x)) (R x) e) hB hL)
  have hA' : PolyT fun x => (T x).2.2 := by fun_prop
  have hA : Unary fun x => (T x).2.2.length := Unary.of_length hA'
  have hLen : Unary fun x => (rBList (tZ (T x).1)).length := Unary.of_length hL
  refine Unary.of_le (Unary.mul hLen (Unary.mul (Unary.const 2) hA)) hS fun x => ?_
  unfold rNv
  have h1 : ∀ e ∈ (rBList (tZ (T x).1)).map (rBits (toDig (T x)) (R x)),
      e ≤ 2 * (T x).2.2.length := by
    intro e he
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 he
    exact RDomPolyT_rBits_le _ _ _
  have h2 := List.sum_le_length_nsmul _ _ h1
  simp only [List.length_map, smul_eq_mul] at h2
  exact h2

end RingCSP.TspRand
