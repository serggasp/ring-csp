module

public import RingCSP.Unif.UConst
public import RingCSP.Unif.UComb

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp

variable {Node O : Type} (T : UTree Node O)

/-- **E04.** Never empty. -/
theorem emitF_ne_nil (f : ℕ) (n : Node) (b : ℕ) : T.emitF f n b ≠ [] := by
  induction f generalizing n b with
  | zero =>
    rcases h : T.kind n <;> simp only [UTree.emitF, h] <;> first | exact emitConst_ne_nil _ _ | simp
  | succ f ih =>
    rcases h : T.kind n <;> simp only [UTree.emitF, h]
    · exact combine_ne_nil _ _ _ _ (fun k _ b' => ih _ b')
    · exact combine_ne_nil _ _ _ _ (fun k _ b' => ih _ b')
    · exact emitConst_ne_nil _ _
    · simp
    · exact ih _ _

/-- **E04.** The emitted program, placed after any `P`, ends with the value of the node. -/
theorem emitF_run {R : Type} [CommRing R] (env : O → R) (f : ℕ) (n : Node)
    (P : List (OInstr O)) :
    (orun env (P ++ T.emitF f n P.length)).getLast? = some (T.valU env f n) := by
  induction f generalizing n P with
  | zero =>
    rcases h : T.kind n <;> simp only [UTree.emitF, UTree.valU, h]
    · simp [orun_snoc, ostep]
    · simp [orun_snoc, ostep]
    · exact emitConst_run env P _
    · simp [orun_snoc, ostep]
    · simp [orun_snoc, ostep]
  | succ f ih =>
    rcases h : T.kind n <;> simp only [UTree.emitF, UTree.valU, h]
    · exact (combine_run env (fun k b' => T.emitF f (T.child n k) b')
        (fun k => T.valU env f (T.child n k)) (T.arity n) (fun k _ P' => ih _ P')
        (fun k _ b' => emitF_ne_nil T f _ b') P).1
    · exact (combine_run env (fun k b' => T.emitF f (T.child n k) b')
        (fun k => T.valU env f (T.child n k)) (T.arity n) (fun k _ P' => ih _ P')
        (fun k _ b' => emitF_ne_nil T f _ b') P).2
    · exact emitConst_run env P _
    · simp [orun_snoc, ostep]
    · exact ih _ P

/-- **E05.** The length of the emitted program is `ulen`. -/
theorem emitF_length (f : ℕ) (n : Node) (b : ℕ) : (T.emitF f n b).length = T.ulen f n := by
  induction f generalizing n b with
  | zero =>
    rcases h : T.kind n <;> simp only [UTree.emitF, UTree.ulen, h] <;>
      first | rfl | exact emitConst_length_indep _ _ _
  | succ f ih =>
    rcases h : T.kind n <;> simp only [UTree.emitF, UTree.ulen, h]
    · rw [combine_length _ _ _ _ (fun k _ b₁ b₂ => by rw [ih, ih])
        (fun k _ b' => emitF_ne_nil T f _ b')]
      simp only [ih]
    · rw [combine_length _ _ _ _ (fun k _ b₁ b₂ => by rw [ih, ih])
        (fun k _ b' => emitF_ne_nil T f _ b')]
      simp only [ih]
    · exact emitConst_length_indep _ _ _
    · rfl
    · exact ih _ _

end RingCSP.Unif
