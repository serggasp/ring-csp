module

public import RingCSP.Main.MainDefs
public import RingCSP.Front.Decode
public import RingCSP.Front.Count
public import RingCSP.TM.T10EncodingOver

@[expose] public section

namespace RingCSP.Main

open Groundwork RingCSP.Front Algolean.Problems.SAT

/-- A clause writes at least as many symbols as it has literals (each literal writes at least two). -/
private theorem basics_clause_le (cl : Clause Variable) :
    (cl.map Literal.name).length ≤ (certificateEncoding.encode cl ++ [(.inr 4 : CodeSymbol)]).length := by
  rw [certificateEncoding_encode_eq_flatMap]
  induction cl with
  | nil => simp
  | cons l rest ih =>
    cases l <;> simp only [List.map_cons, List.flatMap_cons, literalPrefix, List.length_append,
      List.length_cons, List.length_map, List.length_nil, List.cons_append,
      List.nil_append, List.append_assoc] at ih ⊢ <;> omega

/-- The names of all literals number at most the length of the formula's encoding. -/
private theorem basics_names_le_formulaPrefix (F : RingCSPSpec.Formula) :
    (F.flatMap fun cl => cl.map Literal.name).length ≤ (formulaPrefix F).length := by
  induction F with
  | nil => simp [formulaPrefix]
  | cons cl rest ih =>
    have hc := basics_clause_le cl
    have hp : formulaPrefix (cl :: rest) =
        (certificateEncoding.encode cl ++ [(.inr 4 : CodeSymbol)]) ++ formulaPrefix rest := by
      simp [formulaPrefix]
    rw [List.flatMap_cons, hp]
    simp only [List.length_append] at hc ⊢
    omega

/-- Each clause contributes at least one symbol. -/
private theorem basics_length_le_formulaPrefix (F : RingCSPSpec.Formula) :
    F.length ≤ (formulaPrefix F).length := by
  induction F with
  | nil => simp [formulaPrefix]
  | cons cl rest ih =>
    have hp : formulaPrefix (cl :: rest) =
        (certificateEncoding.encode cl ++ [(.inr 4 : CodeSymbol)]) ++ formulaPrefix rest := by
      simp [formulaPrefix]
    rw [hp]
    simp only [List.length_append, List.length_cons] at ih ⊢
    omega

/-- **K00.** -/
theorem length_encWord (F : RingCSPSpec.Formula) : (encWord F).length = 8 * encLen F := by
  unfold encWord encLen
  rw [List.length_flatMap]
  simp [Front.length_code8, Nat.mul_comm]

/-- **K00.** -/
theorem frontW_encWord (F : RingCSPSpec.Formula) :
    frontW (encWord F) = some (hasEmpty F, List.replicate (nVars F) (), ren F) := by
  simp [frontW, encWord, decodeWord_encode]

/-- **K00.** The selector on the code of `F`. -/
theorem preSel_encWord (sch : ℕ → ℕ) (F : RingCSPSpec.Formula) :
    preSel sch (encWord F) =
      bif hasEmpty F then .inl 0 else .inr (spIn (sch (nVars F)) (nVars F) (ren F)) := by
  unfold preSel
  rw [frontW_encWord]
  cases h : hasEmpty F <;> simp [spIn, List.length_replicate]

/-- **K00.** -/
theorem length_encodingOver (Γ : Type) [Nontrivial Γ] (F : RingCSPSpec.Formula) :
    ((encodingOver (Γ := Γ)).encode F).length = 8 * encLen F := by
  rw [Algolean.Problems.SAT.length_encodingOver]
  unfold encLen
  omega

/-- **K00.** -/
theorem nVars_le_encLen (F : RingCSPSpec.Formula) : nVars F ≤ encLen F := by
  unfold nVars encLen occ
  rw [encoding_encode_eq_formulaPrefix, List.length_append]
  have h1 := (List.dedup_sublist (F.flatMap fun cl => cl.map Literal.name)).length_le
  have h2 := basics_names_le_formulaPrefix F
  simp only [List.length_singleton]
  omega

/-- **K00.** -/
theorem length_ren_le_encLen (F : RingCSPSpec.Formula) : (ren F).length ≤ encLen F := by
  have h1 := ren_length_le F
  have h2 := basics_length_le_formulaPrefix F
  unfold encLen
  rw [encoding_encode_eq_formulaPrefix, List.length_append]
  simp only [List.length_singleton]
  omega

end RingCSP.Main
