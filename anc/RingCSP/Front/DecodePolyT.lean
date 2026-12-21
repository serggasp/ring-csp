module

public import RingCSP.Front.PolyTDefs
public import ToTuring.Lib.List3
public import ToTuring.Lib.Table
public import ToTuring.Lib.Unary

@[expose] public section

namespace RingCSP.Front

open Algolean.Problems.SAT Groundwork

private def DecodePolyT_tab : List (ℕ × List Bool) := allSyms.map fun s => (symIdx s, code8 s)

private theorem DecodePolyT_symIdx_eq (bl : List Bool) :
    (symOfBlock bl).map symIdx = (DecodePolyT_tab.find? fun q => q.2 == bl).map Prod.fst := by
  simp only [symOfBlock, DecodePolyT_tab, List.find?_map, Option.map_map]
  rfl

private theorem DecodePolyT_symIdx_polyT : PolyT fun bl => (symOfBlock bl).map symIdx := by
  have h : PolyT fun bl : List Bool => (DecodePolyT_tab.find? fun q => q.2 == bl).map Prod.fst := by
    refine PolyT.optionMap (f := fun (_ : List Bool) (q : ℕ × List Bool) => q.1) (by fun_prop) ?_
    exact PolyT.find? (f := fun bl q => q.2 == bl) (l := fun _ => DecodePolyT_tab)
      (PolyT.beq' (by fun_prop) (by fun_prop)) (PolyT.const _)
  exact h.congr fun bl => (DecodePolyT_symIdx_eq bl).symm

/-- **F02a.** -/
theorem symOfBlock_polyT : PolyT symOfBlock := by
  refine PolyT.of_wd DecodePolyT_symIdx_polyT id (fun _ => rfl) fun bl => ?_
  show wd (symOfBlock bl) = wd ((symOfBlock bl).map symIdx)
  cases symOfBlock bl <;> rfl

private def DecodePolyT_blocks (w : List Bool) : List (List Bool) :=
  (List.range (w.length / 8)).map fun i => (w.drop (8 * i)).take 8

private def DecodePolyT_step (bl : List Bool) (acc : Option (List CodeSymbol)) :
    Option (List CodeSymbol) :=
  (symOfBlock bl).bind fun s => acc.map (s :: ·)

private def DecodePolyT_L (w : List Bool) : Option (List CodeSymbol) :=
  if w.length % 8 = 0 then (DecodePolyT_blocks w).foldr DecodePolyT_step (some []) else none

private theorem DecodePolyT_blocks_cons (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (rest : List Bool) :
    DecodePolyT_blocks (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) =
      [b0, b1, b2, b3, b4, b5, b6, b7] :: DecodePolyT_blocks rest := by
  simp only [DecodePolyT_blocks, List.length_cons]
  rw [show (rest.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) / 8 = rest.length / 8 + 1 by omega,
    List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1

private theorem DecodePolyT_eq : ∀ w, decodeBlocks w = DecodePolyT_L w
  | [] => by simp [decodeBlocks, DecodePolyT_L, DecodePolyT_blocks]
  | [_] => by simp [decodeBlocks, DecodePolyT_L]
  | [_, _] => by simp [decodeBlocks, DecodePolyT_L]
  | [_, _, _] => by simp [decodeBlocks, DecodePolyT_L]
  | [_, _, _, _] => by simp [decodeBlocks, DecodePolyT_L]
  | [_, _, _, _, _] => by simp [decodeBlocks, DecodePolyT_L]
  | [_, _, _, _, _, _] => by simp [decodeBlocks, DecodePolyT_L]
  | [_, _, _, _, _, _, _] => by simp [decodeBlocks, DecodePolyT_L]
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest => by
    rw [decodeBlocks, DecodePolyT_eq rest]
    unfold DecodePolyT_L
    rw [DecodePolyT_blocks_cons, List.foldr_cons]
    have hl : (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).length % 8 = rest.length % 8 := by
      simp only [List.length_cons]; omega
    rw [hl]
    by_cases h : rest.length % 8 = 0
    · simp only [h, ite_true]
      generalize (DecodePolyT_blocks rest).foldr DecodePolyT_step (some []) = o
      unfold DecodePolyT_step
      cases symOfBlock [b0, b1, b2, b3, b4, b5, b6, b7] <;> cases o <;> rfl
    · simp only [h, ite_false]
      cases symOfBlock [b0, b1, b2, b3, b4, b5, b6, b7] <;> rfl

private theorem DecodePolyT_len_sym (s : CodeSymbol) : len s ≤ 14 := by
  have h1 : symIdx s ≤ 7 := by
    rcases s with b | k
    · cases b <;> simp [symIdx]
    · have := k.isLt; simp [symIdx]; omega
  have h2 : Nat.size (symIdx s) ≤ 3 := Nat.size_le.2 (by omega)
  have h3 : len s = len (symIdx s) := rfl
  rw [h3, len_nat]
  omega

private theorem DecodePolyT_blocks_polyT : PolyT DecodePolyT_blocks := by
  have hu : Unary fun w : List Bool => w.length / 8 :=
    Unary.of_le (Unary.of_length PolyT.id') (PolyT.div (PolyT.length PolyT.id') (PolyT.const 8))
      fun w => Nat.div_le_self _ _
  exact PolyT.map (f := fun (w : List Bool) (i : ℕ) => (w.drop (8 * i)).take 8)
    (PolyT.take (PolyT.const 8) (PolyT.drop (PolyT.mul (PolyT.const 8) (by fun_prop)) (by fun_prop)))
    (PolyT.range hu)

private theorem DecodePolyT_step_polyT :
    PolyT fun p : List Bool × List Bool × Option (List CodeSymbol) => DecodePolyT_step p.2.1 p.2.2 := by
  unfold DecodePolyT_step
  refine PolyT.optionBind
    (f := fun (p : List Bool × List Bool × Option (List CodeSymbol)) (s : CodeSymbol) => p.2.2.map (s :: ·))
    ?_ (PolyT.comp symOfBlock_polyT (by fun_prop))
  exact PolyT.optionMap
    (f := fun (q : (List Bool × List Bool × Option (List CodeSymbol)) × CodeSymbol) (l : List CodeSymbol) =>
      q.2 :: l) (by fun_prop) (by fun_prop)

/-- **F02a.** -/
theorem decodeBlocks_polyT : PolyT decodeBlocks := by
  have hf : PolyT fun w : List Bool => (DecodePolyT_blocks w).foldr DecodePolyT_step (some []) := by
    refine PolyT.foldr_add (g := fun _ bl acc => DecodePolyT_step bl acc) DecodePolyT_blocks_polyT
      (PolyT.const _) DecodePolyT_step_polyT ⟨fun _ => 20, PB.const 20, ?_⟩
    intro w c bl _
    unfold DecodePolyT_step
    cases symOfBlock bl with
    | none => simp [len_none]
    | some s =>
      cases c with
      | none => simp [len_none]
      | some l =>
        have := DecodePolyT_len_sym s
        simp only [Option.bind_some, Option.map_some, len_some, len_cons]
        omega
  have h : PolyT DecodePolyT_L := by
    unfold DecodePolyT_L
    exact PolyT.ite' (PolyT.decide_eq (PolyT.mod (PolyT.length PolyT.id') (PolyT.const 8)) (PolyT.const 0))
      hf (PolyT.const _)
  exact h.congr fun w => (DecodePolyT_eq w).symm

end RingCSP.Front
