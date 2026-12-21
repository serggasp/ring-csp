module

public import RingCSP.Unif.UDefs
public import RingCSP.Unif.UComb
public import RingCSP.Unif.USem

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp

variable {Node O : Type} (T : UTree Node O)

/-- Horner steps never emit `eval`. -/
private theorem UEmitLeaf_horner {O : Type} (one : ℕ) (q : O) :
    ∀ (bs : List Bool) (cur b : ℕ), OInstr.eval q ∉ hornerSteps (O := O) one bs cur b
  | [], _, _ => by simp [hornerSteps]
  | x :: bs, cur, b => by
    have ih := UEmitLeaf_horner one q bs
    cases x
    · simpa [hornerSteps] using ih _ _
    · simpa [hornerSteps] using ih _ _

/-- A constant emits no `eval`. -/
private theorem UEmitLeaf_const {O : Type} (z : ℤ) (b : ℕ) (q : O) :
    OInstr.eval q ∉ emitConst (O := O) z b := by
  intro h
  unfold emitConst emitNat at h
  split_ifs at h <;> simp at h
  all_goals exact UEmitLeaf_horner _ q _ _ _ h

/-- The membership of an `eval` in a fold of `combStep`. -/
private theorem UEmitLeaf_fold {O : Type} (E : ℕ → ℕ → List (OInstr O)) (isMul : Bool) (b : ℕ)
    (q : O) : ∀ (l : List ℕ) (st : List (OInstr O) × Option ℕ),
    OInstr.eval q ∈ (l.foldl (combStep E isMul b) st).1 →
      OInstr.eval q ∈ st.1 ∨ ∃ k ∈ l, ∃ b', OInstr.eval q ∈ E k b'
  | [], st, h => Or.inl h
  | k :: l, st, h => by
    rw [List.foldl_cons] at h
    rcases UEmitLeaf_fold E isMul b q l _ h with h1 | ⟨k', hk', b', h2⟩
    · obtain ⟨Q, o⟩ := st
      cases o
      · dsimp only [combStep] at h1
        rcases List.mem_append.mp h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨k, List.mem_cons_self, _, h1⟩
      · dsimp only [combStep] at h1
        rcases List.mem_append.mp h1 with h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr ⟨k, List.mem_cons_self, _, h1⟩
        · rw [List.mem_singleton] at h1
          cases isMul <;> simp at h1
    · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', b', h2⟩

/-- A sum or product emits an `eval` only through a child. -/
private theorem UEmitLeaf_combine {O : Type} (E : ℕ → ℕ → List (OInstr O)) (isMul : Bool)
    (a b : ℕ) (q : O) (h : OInstr.eval q ∈ combine E isMul a b) :
    ∃ k < a, ∃ b', OInstr.eval q ∈ E k b' := by
  unfold combine at h
  split at h
  · cases isMul <;> simp at h
  · rcases UEmitLeaf_fold E isMul b q (List.range a) ([], none) h with h1 | ⟨k, hk, b', h2⟩
    · simp at h1
    · exact ⟨k, List.mem_range.mp hk, b', h2⟩

/-- **N15.** -/
theorem emitF_eval_mem (root : Node) (hh : ∀ n, T.Reach root n → T.HeightOK n) (f : ℕ) (n : Node)
    (hn : T.Reach root n) (b : ℕ) (q : O) (hq : OInstr.eval q ∈ T.emitF f n b) :
    ∃ n', T.Reach root n' ∧ T.kind n' = .eval ∧ T.ev n' = q := by
  induction f generalizing n b with
  | zero =>
    simp only [UTree.emitF] at hq
    split at hq
    · exact absurd hq (UEmitLeaf_const _ _ _)
    · simp at hq
      exact ⟨n, hn, by assumption, hq.symm⟩
    · simp at hq
    · simp at hq
  | succ f ih =>
    simp only [UTree.emitF] at hq
    split at hq
    · obtain ⟨k, hk, b', h2⟩ := UEmitLeaf_combine _ _ _ _ _ hq
      have hnl : ¬ T.IsLeaf n := by
        rename_i heq
        simp [UTree.IsLeaf, heq]
      exact ih (T.child n k) (UTree.Reach.step k hn hnl hk) b' h2
    · obtain ⟨k, hk, b', h2⟩ := UEmitLeaf_combine _ _ _ _ _ hq
      have hnl : ¬ T.IsLeaf n := by
        rename_i heq
        simp [UTree.IsLeaf, heq]
      exact ih (T.child n k) (UTree.Reach.step k hn hnl hk) b' h2
    · exact absurd hq (UEmitLeaf_const _ _ _)
    · simp at hq
      rename_i heq
      exact ⟨n, hn, heq, hq.symm⟩
    · rename_i heq
      have hnl : ¬ T.IsLeaf n := by
        simp [UTree.IsLeaf, heq]
      have hpos : 0 < T.arity n := (hh n hn).2 heq
      exact ih (T.child n (T.argminIdx n))
        (UTree.Reach.step _ hn hnl (T.argminIdx_lt n hpos)) b hq

end RingCSP.Unif
