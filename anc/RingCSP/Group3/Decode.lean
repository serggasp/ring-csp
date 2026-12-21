module

public import RingCSP.Group3.G3Defs
public import RingCSP.Front.PolyTDefs
public import ToTuring.Lib.List3
public import ToTuring.Lib.Table
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2

@[expose] public section

namespace RingCSP.Group3

open Groundwork RingCSPSpecUniform

private theorem Decode_pairs (acc : List (List Bool)) (cur bs : List Bool) :
    (bs.flatMap fun b => [true, b]).foldl decStep (acc, cur, false) = (acc, cur ++ bs, false) := by
  induction bs generalizing cur with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, decStep, ite_true, Bool.false_eq_true, ite_false]
    rw [ih]; simp

private theorem Decode_encNat (acc : List (List Bool)) (k : ℕ) :
    (encNat k).foldl decStep (acc, [], false) = (acc ++ [Nat.bits k], [], false) := by
  rw [encNat, List.foldl_append, Decode_pairs]
  simp [decStep]

private theorem Decode_encNats (acc : List (List Bool)) (l : List ℕ) :
    (encNats l).foldl decStep (acc, [], false) = (acc ++ l.map Nat.bits, [], false) := by
  induction l generalizing acc with
  | nil => simp [encNats]
  | cons k l ih =>
    have : encNats (k :: l) = encNat k ++ encNats l := by simp [encNats]
    rw [this, List.foldl_append, Decode_encNat, ih]
    simp

/-- **Group3-01.** The decoder inverts `encNats`. -/
theorem decNats_encNats (l : List ℕ) : decNats (encNats l) = l := by
  rw [decNats, Decode_encNats]
  simp only [List.nil_append, List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro k _
  exact PolyT.bval_bits k

/-- **Group3-01.** The decoder is polynomial-time. -/
theorem decNats_polyT : PolyT decNats := by
  have hstep : PolyT (fun p : List Bool × (List (List Bool) × List Bool × Bool) × Bool =>
      decStep p.2.1 p.2.2) := by
    unfold decStep
    fun_prop
  have hf : PolyT (fun w : List Bool => w.foldl (fun st x => decStep st x) ([], [], false)) := by
    refine PolyT.foldl_add (l := id) (a := fun _ => (([] : List (List Bool)), ([] : List Bool), false))
      (g := fun _ st x => decStep st x) (by fun_prop) (by fun_prop) hstep ⟨fun _ => 5, PB.const 5, ?_⟩
    intro w st x _
    obtain ⟨acc, cur, f⟩ := st
    unfold decStep
    cases f <;> cases x <;>
      simp only [len_pair, len_bool, Bool.false_eq_true, ite_true, ite_false] <;>
      [have := len_append acc [cur]; skip; have := len_append cur [false]; have := len_append cur [true]] <;>
      simp_all [len_cons, len_nil, len_bool] <;> omega
  have := PolyT.map (f := fun _ (bs : List Bool) => bs.foldr Nat.bit 0)
    (PolyT.ofBits (by fun_prop)) (PolyT.fst hf)
  exact this

end RingCSP.Group3
