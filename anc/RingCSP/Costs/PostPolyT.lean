module

public import RingCSP.Costs.CostDefs
public import RingCSP.Costs.ParsePPolyT
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

open Groundwork.PolyT in
private theorem PostPolyT_encNat : PolyT encNat := by
  unfold encNat
  have hb : PolyT fun k : ℕ => Nat.bits k := bits id'
  exact append (flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop) hb) (by fun_prop)

open Groundwork.PolyT in
private theorem PostPolyT_encNats : PolyT encNats := by
  unfold encNats
  exact flatMap (f := fun _ (k : ℕ) => encNat k) (PostPolyT_encNat.comp (by fun_prop)) (by fun_prop)

open Groundwork.PolyT in
private theorem PostPolyT_signAbs : PolyT signAbs := by
  unfold signAbs
  exact cons' (ite' (decide_ltZ id' (const 0)) (const 1) (const 0))
    (cons' (natAbs id') (const []))

open Groundwork.PolyT in
private theorem PostPolyT_ofBitsZ : PolyT ofBitsZ := by
  have h : PolyT fun l : List Bool => if l.headD false = true
      then -((l.tail.foldr Nat.bit 0 : ℕ) : ℤ) else ((l.tail.foldr Nat.bit 0 : ℕ) : ℤ) :=
    ite' (by fun_prop) (negZ (natCast (ofBits (tail id')))) (natCast (ofBits (tail id')))
  refine h.congr fun l => ?_
  cases l <;> simp [ofBitsZ]

private theorem PostPolyT_unary_pow {α : Type} [Enc α] {f : α → ℕ} (hf : Unary f) (k : ℕ) :
    Unary fun x => f x ^ k := by
  induction k with
  | zero => simpa using Unary.const (α := α) 1
  | succ k ih => simpa [pow_succ] using Unary.mul ih hf

private theorem PostPolyT_parse_W_le (s : ℕ) (l : List ℕ) : (parseP s l).2.1 ≤ l.length := by
  unfold parseP
  simp only
  exact (List.takeWhile_sublist _).length_le.trans (List.drop_sublist _ _).length_le

/-- `2 ^ (β · r)` with `r` cut at `K` (the cut is the identity on `range K`). -/
private theorem PostPolyT_pow {α : Type} [Enc α] {β K : α → ℕ} (hβ : Unary β) (hK : Unary K) :
    PolyT fun q : α × ℕ => 2 ^ (β q.1 * min q.2 (K q.1)) := by
  refine Groundwork.PolyT.two_pow (Unary.of_le (g := fun q : α × ℕ => β q.1 * K q.1)
    (Unary.mul (hβ.comp Groundwork.PolyT.id'.fst) (hK.comp Groundwork.PolyT.id'.fst))
    (Groundwork.PolyT.mul ((Unary.poly hβ).comp Groundwork.PolyT.id'.fst)
      (Groundwork.PolyT.min' Groundwork.PolyT.id'.snd ((Unary.poly hK).comp Groundwork.PolyT.id'.fst)))
    fun q => Nat.mul_le_mul_left _ (min_le_right _ _))

private theorem PostPolyT_hOff_eq (β K : ℕ) :
    hOff β K = ((List.range K).map fun r => 2 ^ (β - 1) * 2 ^ (β * min r K)).sum := by
  unfold hOff
  congr 1
  refine List.map_congr_left fun r hr => ?_
  rw [min_eq_left (List.mem_range.1 hr).le]

private theorem PostPolyT_digitsZ_eq (β K : ℕ) (z : ℤ) :
    digitsZ β K z = (List.range K).map fun r =>
      ((((z + hOff β K).toNat / 2 ^ (β * min r K)) % 2 ^ β : ℕ) : ℤ) - 2 ^ (β - 1) := by
  unfold digitsZ
  refine List.map_congr_left fun r hr => ?_
  rw [min_eq_left (List.mem_range.1 hr).le]

set_option maxHeartbeats 800000 in
theorem postC_polyT (s : ℕ) : PolyT (postC s) := by
  open Groundwork.PolyT in
  have hd : PolyT fun p : List Bool × List Bool => RingCSP.Group3.decNats p.1 :=
    RingCSP.Group3.decNats_polyT.comp id'.fst
  have hx : PolyT fun p : List Bool × List Bool => parseP s (RingCSP.Group3.decNats p.1) :=
    (parseP_polyT s).comp hd
  have hW : Unary fun p : List Bool × List Bool => (parseP s (RingCSP.Group3.decNats p.1)).2.1 :=
    Unary.of_le (Unary.of_length hd) hx.snd.fst fun p => PostPolyT_parse_W_le s _
  have hm : Unary fun p : List Bool × List Bool => (parseP s (RingCSP.Group3.decNats p.1)).2.2.2.length :=
    Unary.of_length hx.snd.snd.snd
  have hK : Unary fun p : List Bool × List Bool =>
      ((parseP s (RingCSP.Group3.decNats p.1)).2.2.2.length *
        (parseP s (RingCSP.Group3.decNats p.1)).2.1 + 1) ^ s :=
    PostPolyT_unary_pow (Unary.add (Unary.mul hm hW) (Unary.const 1)) s
  have hβ : Unary fun p : List Bool × List Bool => kβ s p.1 := by
    unfold kβ
    exact Unary.mul (Unary.const _)
      (PostPolyT_unary_pow (Unary.add (Unary.of_length id'.fst) (Unary.const 1)) 2)
  have hβ1 : PolyT fun p : List Bool × List Bool => 2 ^ (kβ s p.1 - 1) :=
    two_pow (Unary.of_le hβ (sub (Unary.poly hβ) (const 1)) fun _ => Nat.sub_le _ _)
  have hG := PostPolyT_pow hβ hK
  have hR := range hK
  have hOffP : PolyT fun p : List Bool × List Bool =>
      hOff (kβ s p.1) (((parseP s (RingCSP.Group3.decNats p.1)).2.2.2.length *
        (parseP s (RingCSP.Group3.decNats p.1)).2.1 + 1) ^ s) := by
    refine (sum (map (f := fun (p : List Bool × List Bool) (r : ℕ) =>
      2 ^ (kβ s p.1 - 1) * 2 ^ (kβ s p.1 * min r (((parseP s (RingCSP.Group3.decNats p.1)).2.2.2.length *
        (parseP s (RingCSP.Group3.decNats p.1)).2.1 + 1) ^ s))) (mul (hβ1.comp id'.fst) hG) hR)).congr
      fun p => (PostPolyT_hOff_eq _ _).symm
  have hz : PolyT fun p : List Bool × List Bool => ofBitsZ p.2 := PostPolyT_ofBitsZ.comp id'.snd
  have hN : PolyT fun p : List Bool × List Bool => (ofBitsZ p.2 + (hOff (kβ s p.1)
      (((parseP s (RingCSP.Group3.decNats p.1)).2.2.2.length *
        (parseP s (RingCSP.Group3.decNats p.1)).2.1 + 1) ^ s) : ℕ)).toNat :=
    toNat (addZ hz (natCast hOffP))
  have hDig : PolyT fun p : List Bool × List Bool =>
      digitsZ (kβ s p.1) (((parseP s (RingCSP.Group3.decNats p.1)).2.2.2.length *
        (parseP s (RingCSP.Group3.decNats p.1)).2.1 + 1) ^ s) (ofBitsZ p.2) := by
    refine (map (f := fun (p : List Bool × List Bool) (r : ℕ) =>
      ((((ofBitsZ p.2 + (hOff (kβ s p.1)
      (((parseP s (RingCSP.Group3.decNats p.1)).2.2.2.length *
        (parseP s (RingCSP.Group3.decNats p.1)).2.1 + 1) ^ s) : ℕ)).toNat /
        2 ^ (kβ s p.1 * min r (((parseP s (RingCSP.Group3.decNats p.1)).2.2.2.length *
        (parseP s (RingCSP.Group3.decNats p.1)).2.1 + 1) ^ s))) % 2 ^ kβ s p.1 : ℕ) : ℤ) -
        2 ^ (kβ s p.1 - 1)) ?_ hR).congr fun p => (PostPolyT_digitsZ_eq _ _ _).symm
    refine subZ (natCast (mod (div (hN.comp id'.fst) hG) (two_pow (hβ.comp id'.fst)))) ?_
    exact (natCast (hβ1.comp id'.fst)).congr fun q => by push_cast; rfl
  unfold postC
  exact PostPolyT_encNats.comp (flatMap (f := fun _ (z : ℤ) => signAbs z)
    (PostPolyT_signAbs.comp id'.snd) hDig)

end RingCSP.Costs
