module

public import RingCSP.WFree.PtDefs

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont RingCSP.ContSp
  RingCSP.Value

/-- **N1.** `powMod` is `b^e mod M`. -/
theorem powMod_eq (b e M : ℕ) : powMod b e M = b ^ e % M := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit c n h ih =>
    unfold powMod at ih ⊢
    rw [Nat.bits_append_bit _ _ h, List.foldr_cons, ih]
    cases c
    · simp only [Bool.false_eq_true, ite_false, Nat.bit_false]
      rw [show 2 * n = n + n by omega, pow_add, Nat.mul_mod]
      simp
    · simp only [ite_true, Nat.bit_true]
      rw [show 2 * n + 1 = (n + n) + 1 by omega, pow_succ, pow_add, Nat.mul_mod (b ^ n * b ^ n) b M,
        Nat.mul_mod (b ^ n) (b ^ n) M]
      simp

/-- One step of `powMod` over the digits, from the top: square, multiply by `b` if the digit is 1,
reduce modulo `M`. -/
def N1_step (b M : ℕ) (bit : Bool) (acc : ℕ) : ℕ :=
  bif bit then acc * acc % M * b % M else acc * acc % M

theorem N1_step_eq (b M : ℕ) (bit : Bool) (acc : ℕ) :
    N1_step b M bit acc = if bit then acc * acc % M * b % M else acc * acc % M := by
  cases bit <;> rfl

theorem N1_powMod_eq_foldr (b e M : ℕ) :
    powMod b e M = (Nat.bits e).foldr (N1_step b M) (1 % M) := by
  unfold powMod
  congr 1
  funext bit acc
  exact (N1_step_eq b M bit acc).symm

theorem N1_foldr_lt (b M : ℕ) (hM : 0 < M) (l : List Bool) (a : ℕ) (ha : a < M) :
    l.foldr (N1_step b M) a < M := by
  induction l with
  | nil => exact ha
  | cons c l ih =>
    rw [List.foldr_cons]
    cases c <;> simp only [N1_step, Bool.cond_false, Bool.cond_true] <;>
      exact Nat.mod_lt _ hM

theorem N1_len_max (M : ℕ) : len (max 1 M) ≤ len M + 3 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [len_nat]
  · rw [max_eq_right (by omega)]
    omega

/-- **N1.** `powMod` is polynomial-time. -/
theorem powMod_polyT : PolyT fun z : ℕ × ℕ × ℕ => powMod z.1 z.2.1 (max 1 z.2.2) := by
  have hstep : PolyT fun p : (ℕ × ℕ × ℕ) × Bool × ℕ => N1_step p.1.1 (max 1 p.1.2.2) p.2.1 p.2.2 := by
    unfold N1_step
    fun_prop
  have h := PolyT.foldr (l := fun z : ℕ × ℕ × ℕ => Nat.bits z.2.1)
    (a := fun z : ℕ × ℕ × ℕ => 1 % max 1 z.2.2)
    (g := fun z bit acc => N1_step z.1 (max 1 z.2.2) bit acc)
    (by fun_prop) (by fun_prop) (by simpa using hstep)
    ⟨fun n => n + 3, PB.add PB.id' (PB.const 3), fun x k => ?_⟩
  · refine h.congr fun z => ?_
    rw [N1_powMod_eq_foldr]
  · obtain ⟨b, e, M⟩ := x
    have hM : 0 < max 1 M := by omega
    have hv := N1_foldr_lt b (max 1 M) hM ((Nat.bits e).drop k) (1 % max 1 M) (Nat.mod_lt _ hM)
    have h1 : len (((Nat.bits e).drop k).foldr (fun bit acc => N1_step b (max 1 M) bit acc) (1 % max 1 M))
        ≤ len (max 1 M) := len_nat_mono hv.le
    have h2 := N1_len_max M
    simp only [len_pair] at h1 h2 ⊢
    omega

end RingCSP.WFree
