module

public import RingCSP.Unif.UDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp

variable {O R : Type} [CommRing R]

/-- **E01.** One more instruction appends its value. -/
theorem orun_snoc (env : O → R) (P : List (OInstr O)) (i : OInstr O) :
    orun env (P ++ [i]) = orun env P ++ [ostep env (orun env P) i] := by
  simp [orun, List.foldl_append]

/-- **E01.** One result per instruction. -/
theorem orun_length (env : O → R) (P : List (OInstr O)) : (orun env P).length = P.length := by
  induction P using List.reverseRecOn with
  | nil => simp [orun]
  | append_singleton P i ih => simp [orun_snoc, ih]

/-- **E01.** Appending instructions does not change the earlier results. -/
theorem orun_append_prefix (env : O → R) (P Q : List (OInstr O)) :
    (orun env (P ++ Q)).take P.length = orun env P := by
  induction Q using List.reverseRecOn with
  | nil => simp [orun_length]
  | append_singleton Q i ih =>
    rw [← List.append_assoc, orun_snoc, ← ih, List.take_append_of_le_length]
    simp [orun_length]

/-- **E01.** The earlier registers, read with `getD`. -/
theorem orun_getD_append (env : O → R) (P Q : List (OInstr O)) (k : ℕ) (hk : k < P.length) :
    (orun env (P ++ Q)).getD k 0 = (orun env P).getD k 0 := by
  have h := orun_append_prefix env P Q
  rw [← h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  simp [hk]

end RingCSP.Unif
