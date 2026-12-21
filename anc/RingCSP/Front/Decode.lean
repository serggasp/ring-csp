module

public import RingCSP.Front.FrontDefs

@[expose] public section

namespace RingCSP.Front

open Algolean.Problems.SAT

theorem length_code8 (s : CodeSymbol) : (code8 s).length = 8 := by
  simp [code8]

theorem code8_injective : Function.Injective code8 := by
  intro a b h
  revert a b
  decide

theorem symOfBlock_code8 (s : CodeSymbol) : symOfBlock (code8 s) = some s := by
  revert s
  decide

theorem decodeBlocks_flatMap_code8 (w : List CodeSymbol) :
    decodeBlocks (w.flatMap code8) = some w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have h := symOfBlock_code8 s
    revert h
    rcases s with b | k
    · cases b <;> intro h <;> simp_all [List.flatMap_cons, code8, symIdx, decodeBlocks, List.range_succ]
    · intro h
      fin_cases k <;> simp_all [List.flatMap_cons, code8, symIdx, decodeBlocks, List.range_succ]

private def Decode_step (o : Option PSt) (s : CodeSymbol) : Option PSt := o.bind fun st => pStep st s

private theorem Decode_name (F : RingCSPSpec.Formula) (cl : Clause Variable) (ng : Bool)
    (name nm : Variable) :
    (name.map Sum.inl : List CodeSymbol).foldl Decode_step (some (2, F, cl, ng, nm)) =
      some (2, F, cl, ng, nm ++ name) := by
  induction name generalizing nm with
  | nil => simp
  | cons b name ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [show Decode_step (some (2, F, cl, ng, nm)) (Sum.inl b) = some (2, F, cl, ng, nm ++ [b])
      from rfl, ih]
    simp

private theorem Decode_lit (F : RingCSPSpec.Formula) (cl : Clause Variable) (l : Literal Variable) :
    (literalPrefix l).foldl Decode_step (some (0, F, cl, false, [])) =
      some (0, F, cl ++ [l], false, []) := by
  cases l with
  | pos name =>
    simp only [literalPrefix, List.foldl_cons, List.foldl_append]
    rw [show Decode_step (some (0, F, cl, false, [])) (Sum.inr 0) = some (2, F, cl, false, [])
      from rfl, Decode_name]
    rfl
  | neg name =>
    simp only [literalPrefix, List.foldl_cons, List.foldl_append]
    rw [show Decode_step (some (0, F, cl, false, [])) (Sum.inr 1) = some (2, F, cl, true, [])
      from rfl, Decode_name]
    rfl

private theorem Decode_lits (F : RingCSPSpec.Formula) (cl lits : Clause Variable) :
    (lits.flatMap literalPrefix).foldl Decode_step (some (0, F, cl, false, [])) =
      some (0, F, cl ++ lits, false, []) := by
  induction lits generalizing cl with
  | nil => simp
  | cons l lits ih =>
    rw [List.flatMap_cons, List.foldl_append, Decode_lit, ih]
    simp

private theorem Decode_clause (F : RingCSPSpec.Formula) (c : Clause Variable) :
    (certificateEncoding.encode c ++ [Sum.inr 4]).foldl Decode_step (some (0, F, [], false, [])) =
      some (0, F ++ [c], [], false, []) := by
  rw [certificateEncoding_encode_eq_flatMap, List.foldl_append, List.foldl_append, Decode_lits]
  rfl

private theorem Decode_formula (F₀ F : RingCSPSpec.Formula) :
    (formulaPrefix F).foldl Decode_step (some (0, F₀, [], false, [])) =
      some (0, F₀ ++ F, [], false, []) := by
  induction F generalizing F₀ with
  | nil => simp [formulaPrefix]
  | cons c F ih =>
    have : formulaPrefix (c :: F) = (certificateEncoding.encode c ++ [Sum.inr 4]) ++
        formulaPrefix F := by simp [formulaPrefix]
    rw [this, List.foldl_append, Decode_clause, ih]
    simp

theorem parseSyms_encode (F : RingCSPSpec.Formula) : parseSyms (encoding.encode F) = some F := by
  have h : (encoding.encode F).foldl Decode_step (some pInit) = some (4, F, [], false, []) := by
    rw [encoding_encode_eq_formulaPrefix, List.foldl_append, pInit, Decode_formula]
    rfl
  unfold parseSyms
  have h' : (encoding.encode F).foldl (fun o s => o.bind fun st => pStep st s) (some pInit) =
      some (4, F, [], false, []) := h
  rw [h']
  rfl

/-- **F01.** The decoder inverts the TM2 input word. -/
theorem decodeWord_encode (F : RingCSPSpec.Formula) :
    decodeWord ((encoding.encode F).flatMap code8) = some F := by
  simp [decodeWord, decodeBlocks_flatMap_code8, parseSyms_encode]

end RingCSP.Front
