module

public import RingCSP.Space.RConst
public import RingCSP.Space.RComb

@[expose] public section

namespace RingCSP.Unif.UTree

open RingCSPSpec RingCSPSpecSpace RingCSP.Space

variable {Node O : Type} (T : UTree Node O)

/-- Every destination is `≥ r`. -/
theorem remitF_dest (f : ℕ) (n : Node) (r : ℕ) : ∀ ins ∈ T.remitF f n r, r ≤ ins.dest := by
  induction f generalizing n r with
  | zero =>
    rcases h : T.kind n <;> simp only [UTree.remitF, h]
    · intro ins hins
      rcases List.mem_singleton.1 hins with rfl
      simp [RInstr.dest]
    · intro ins hins
      rcases List.mem_singleton.1 hins with rfl
      simp [RInstr.dest]
    · exact fun ins hins => by
        rcases rConst_dest (Q := O) (T.cval n) r ins hins with h' | h' <;> omega
    · intro ins hins
      rcases List.mem_singleton.1 hins with rfl
      simp [RInstr.dest]
    · intro ins hins
      rcases List.mem_singleton.1 hins with rfl
      simp [RInstr.dest]
  | succ f ih =>
    rcases h : T.kind n <;> simp only [UTree.remitF, h]
    · exact rComb_dest (fun k r' => T.remitF f (T.child n k) r') (T.arity n) r false (fun k _ r' ins hins => ih (T.child n k) r' ins hins)
    · exact rComb_dest (fun k r' => T.remitF f (T.child n k) r') (T.arity n) r true (fun k _ r' ins hins => ih (T.child n k) r' ins hins)
    · exact fun ins hins => by
        rcases rConst_dest (Q := O) (T.cval n) r ins hins with h' | h' <;> omega
    · intro ins hins
      rcases List.mem_singleton.1 hins with rfl
      simp [RInstr.dest]
    · exact fun ins hins => ih _ _ ins hins

/-- Every named register is in `[r, r + f + 2)`. -/
theorem remitF_regs (f : ℕ) (n : Node) (r : ℕ) :
    ∀ ins ∈ T.remitF f n r, ∀ i ∈ ins.regs, r ≤ i ∧ i < r + f + 2 := by
  induction f generalizing n r with
  | zero =>
    rcases h : T.kind n <;> simp only [UTree.remitF, h]
    · intro ins hins i hi
      rcases List.mem_singleton.1 hins with rfl
      simp [RInstr.regs] at hi
      omega
    · intro ins hins i hi
      rcases List.mem_singleton.1 hins with rfl
      simp [RInstr.regs] at hi
      omega
    · intro ins hins i hi
      have := rConst_regs (Q := O) (T.cval n) r ins hins i hi
      omega
    · intro ins hins i hi
      rcases List.mem_singleton.1 hins with rfl
      simp [RInstr.regs] at hi
      omega
    · intro ins hins i hi
      rcases List.mem_singleton.1 hins with rfl
      simp [RInstr.regs] at hi
      omega
  | succ f ih =>
    rcases h : T.kind n <;> simp only [UTree.remitF, h]
    · intro ins hins i hi
      have := rComb_regs (fun k r' => T.remitF f (T.child n k) r') (T.arity n) r (f + 2) false (by omega)
        (fun k _ r' ins' hins' i' hi' => by
          have := ih (T.child n k) r' ins' hins' i' hi'
          omega) ins hins i hi
      omega
    · intro ins hins i hi
      have := rComb_regs (fun k r' => T.remitF f (T.child n k) r') (T.arity n) r (f + 2) true (by omega)
        (fun k _ r' ins' hins' i' hi' => by
          have := ih (T.child n k) r' ins' hins' i' hi'
          omega) ins hins i hi
      omega
    · intro ins hins i hi
      have := rConst_regs (Q := O) (T.cval n) r ins hins i hi
      omega
    · intro ins hins i hi
      rcases List.mem_singleton.1 hins with rfl
      simp [RInstr.regs] at hi
      omega
    · intro ins hins i hi
      have := ih (T.child n (T.argminIdx n)) r ins hins i hi
      omega

/-- At most twice the length of the straight-line program. -/
theorem remitF_length_le (f : ℕ) (n : Node) (r : ℕ) :
    (T.remitF f n r).length ≤ 2 * T.ulen f n := by
  induction f generalizing n r with
  | zero =>
    rcases h : T.kind n <;> simp only [UTree.remitF, UTree.ulen, h]
    · simp
    · simp
    · exact rConst_length_le (O := O) (T.cval n) r
    · simp
    · simp
  | succ f ih =>
    rcases h : T.kind n <;> simp only [UTree.remitF, UTree.ulen, h]
    · have hl := rComb_length_le (fun k r' => T.remitF f (T.child n k) r') (T.arity n) r false
        (fun k => 2 * T.ulen f (T.child n k))
        (fun k _ r' => ih (T.child n k) r')
      have key : (∑ k ∈ Finset.range (T.arity n), 2 * T.ulen f (T.child n k)) =
          2 * ∑ k ∈ Finset.range (T.arity n), T.ulen f (T.child n k) := by
        rw [Finset.mul_sum]
      by_cases ha : T.arity n = 0
      · simp only [ha, ite_true] at hl ⊢
        omega
      · simp only [ha, ite_false] at hl ⊢
        omega
    · have hl := rComb_length_le (fun k r' => T.remitF f (T.child n k) r') (T.arity n) r true
        (fun k => 2 * T.ulen f (T.child n k))
        (fun k _ r' => ih (T.child n k) r')
      have key : (∑ k ∈ Finset.range (T.arity n), 2 * T.ulen f (T.child n k)) =
          2 * ∑ k ∈ Finset.range (T.arity n), T.ulen f (T.child n k) := by
        rw [Finset.mul_sum]
      by_cases ha : T.arity n = 0
      · simp only [ha, ite_true] at hl ⊢
        omega
      · simp only [ha, ite_false] at hl ⊢
        omega
    · exact rConst_length_le (O := O) (T.cval n) r
    · simp
    · exact ih (T.child n (T.argminIdx n)) r

/-- The value of `n` ends in register `r`, from any registers. -/
theorem remitF_run {R : Type} [CommRing R] (env : O → R) (f : ℕ) (n : Node) (r : ℕ)
    (regs : ℕ → R) : rrunFrom env regs (T.remitF f n r) r = T.valU env f n := by
  induction f generalizing n r regs with
  | zero =>
    rcases h : T.kind n <;> simp only [UTree.remitF, UTree.valU, h]
    · simp [rrunFrom, rstep]
    · simp [rrunFrom, rstep]
    · exact rConst_run env regs _ r
    · simp [rrunFrom, rstep]
    · simp [rrunFrom, rstep]
  | succ f ih =>
    rcases h : T.kind n <;> simp only [UTree.remitF, UTree.valU, h]
    · exact (rComb_run env (fun k r' => T.remitF f (T.child n k) r') (T.arity n) r
        (fun k => T.valU env f (T.child n k))
        (fun k _ r' regs' => ih (T.child n k) r' regs')
        (fun k _ r' ins hins => T.remitF_dest f (T.child n k) r' ins hins) regs).1
    · exact (rComb_run env (fun k r' => T.remitF f (T.child n k) r') (T.arity n) r
        (fun k => T.valU env f (T.child n k))
        (fun k _ r' regs' => ih (T.child n k) r' regs')
        (fun k _ r' ins hins => T.remitF_dest f (T.child n k) r' ins hins) regs).2
    · exact rConst_run env regs _ r
    · simp [rrunFrom, rstep]
    · exact ih _ _ regs

end RingCSP.Unif.UTree
