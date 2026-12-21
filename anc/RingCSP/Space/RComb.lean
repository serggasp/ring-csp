module

public import RingCSP.Space.RRun

@[expose] public section

namespace RingCSP.Space

open RingCSPSpec RingCSPSpecSpace

variable {Q R : Type} [CommRing R] (env : Q → R)

section

variable (E : ℕ → ℕ → List (RInstr Q)) (a r s : ℕ)

/-- The combining instruction. -/
private def RComb_op {Q : Type} (isMul : Bool) (r : ℕ) : RInstr Q :=
  if isMul then .mul r r (r + 1) else .add r r (r + 1)

private theorem RComb_eq (isMul : Bool) (ha : a ≠ 0) :
    rComb E isMul a r = E 0 r ++ (List.range (a - 1)).flatMap fun k =>
      E (k + 1) (r + 1) ++ [RComb_op isMul r] := by
  simp only [rComb, ha, ite_false, RComb_op]

private theorem RComb_aux (isMul : Bool) (v : ℕ → R)
    (hrun : ∀ k < a, ∀ r', ∀ regs : ℕ → R, rrunFrom env regs (E k r') r' = v k)
    (hdest : ∀ k < a, ∀ r', ∀ ins ∈ E k r', r' ≤ ins.dest) (regs : ℕ → R) :
    ∀ b, b + 1 ≤ a →
      rrunFrom env regs (E 0 r ++ (List.range b).flatMap fun k =>
        E (k + 1) (r + 1) ++ [RComb_op isMul r]) r =
      if isMul then ∏ k ∈ Finset.range (b + 1), v k else ∑ k ∈ Finset.range (b + 1), v k := by
  intro b
  induction b with
  | zero =>
    intro h
    have := hrun 0 (by omega) r regs
    cases isMul <;> simp [this]
  | succ b ih =>
    intro h
    rw [List.range_succ, List.flatMap_append, ← List.append_assoc, rrunFrom_append]
    set X := rrunFrom env regs (E 0 r ++ (List.range b).flatMap fun k =>
        E (k + 1) (r + 1) ++ [RComb_op isMul r]) with hX
    have hXr := ih (by omega)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [rrunFrom_append]
    have h1 : rrunFrom env X (E (b + 1) (r + 1)) r = X r :=
      rrunFrom_of_ne env X _ r (fun ins hins => by
        have := hdest (b + 1) (by omega) (r + 1) ins hins
        omega)
    have h2 : rrunFrom env X (E (b + 1) (r + 1)) (r + 1) = v (b + 1) :=
      hrun (b + 1) (by omega) (r + 1) X
    cases isMul <;>
      simp only [RComb_op, rrunFrom_cons, rrunFrom_nil, rstep, Function.update_self, h1, h2,
        hXr, Bool.false_eq_true, ite_false, ite_true, Finset.sum_range_succ _ (b + 1),
        Finset.prod_range_succ _ (b + 1)]

/-- The sum and the product of the children's values end in register `r`. -/
theorem rComb_run (v : ℕ → R)
    (hrun : ∀ k < a, ∀ r', ∀ regs : ℕ → R, rrunFrom env regs (E k r') r' = v k)
    (hdest : ∀ k < a, ∀ r', ∀ ins ∈ E k r', r' ≤ ins.dest) (regs : ℕ → R) :
    rrunFrom env regs (rComb E false a r) r = ∑ k ∈ Finset.range a, v k ∧
      rrunFrom env regs (rComb E true a r) r = ∏ k ∈ Finset.range a, v k := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [rComb, rstep]
  · have hb : a - 1 + 1 = a := by omega
    refine ⟨?_, ?_⟩
    · rw [RComb_eq E a r false (by omega), RComb_aux env E a r false v hrun hdest regs (a - 1)
        (by omega), hb]
      rfl
    · rw [RComb_eq E a r true (by omega), RComb_aux env E a r true v hrun hdest regs (a - 1)
        (by omega), hb]
      rfl

/-- Every destination is `≥ r`. -/
theorem rComb_dest (isMul : Bool) (hdest : ∀ k < a, ∀ r', ∀ ins ∈ E k r', r' ≤ ins.dest) :
    ∀ ins ∈ rComb E isMul a r, r ≤ ins.dest := by
  intro ins hins
  by_cases ha : a = 0
  · subst ha
    cases isMul <;> simp_all [rComb, RInstr.dest]
  · rw [RComb_eq E a r isMul ha] at hins
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton] at hins
    rcases hins with h | ⟨k, hk, h | h⟩
    · exact hdest 0 (by omega) r ins h
    · have := hdest (k + 1) (by omega) (r + 1) ins h
      omega
    · subst h
      cases isMul <;> simp [RComb_op, RInstr.dest]

/-- If every child program with target `r'` names only registers in `[r', r' + s)`, `1 ≤ s`, then
the combination names only registers in `[r, r + s + 1)`. -/
theorem rComb_regs (isMul : Bool) (hs : 1 ≤ s)
    (hregs : ∀ k < a, ∀ r', ∀ ins ∈ E k r', ∀ i ∈ ins.regs, r' ≤ i ∧ i < r' + s) :
    ∀ ins ∈ rComb E isMul a r, ∀ i ∈ ins.regs, r ≤ i ∧ i < r + s + 1 := by
  intro ins hins i hi
  by_cases ha : a = 0
  · subst ha
    cases isMul <;> simp_all [rComb, RInstr.regs]
  · rw [RComb_eq E a r isMul ha] at hins
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton] at hins
    rcases hins with h | ⟨k, hk, h | h⟩
    · have := hregs 0 (by omega) r ins h i hi
      omega
    · have := hregs (k + 1) (by omega) (r + 1) ins h i hi
      omega
    · subst h
      cases isMul <;> simp [RComb_op, RInstr.regs] at hi <;> omega

/-- The length, given bounds `ℓ k` on the lengths of the children (for every target). -/
theorem rComb_length_le (isMul : Bool) (ℓ : ℕ → ℕ)
    (hlen : ∀ k < a, ∀ r', (E k r').length ≤ ℓ k) :
    (rComb E isMul a r).length ≤
      if a = 0 then 1 else (∑ k ∈ Finset.range a, ℓ k) + (a - 1) := by
  by_cases ha : a = 0
  · subst ha
    simp [rComb]
  · simp only [ha, ite_false]
    rw [RComb_eq E a r isMul ha]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel, List.length_append]
    have key : ∀ c, c ≤ b → ((List.range c).flatMap fun k =>
        E (k + 1) (r + 1) ++ [RComb_op isMul r]).length ≤
        (∑ k ∈ Finset.range c, ℓ (k + 1)) + c := by
      intro c
      induction c with
      | zero => intro; simp
      | succ c ih =>
        intro hc
        rw [List.range_succ, List.flatMap_append, List.length_append, Finset.sum_range_succ]
        have := ih (by omega)
        have := hlen (c + 1) (by omega) (r + 1)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
          List.length_singleton]
        omega
    have h0 := hlen 0 (by omega) r
    have := key b le_rfl
    rw [Finset.sum_range_succ']
    omega

end

end RingCSP.Space
