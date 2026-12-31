module

public import RingCSP.Space.RRun
public import RingCSP.Unif.UConst

@[expose] public section

namespace RingCSP.Space

open RingCSPSpec RingCSPSpecSpace RingCSP.Unif

variable {Q R : Type} [CommRing R] (env : Q → R)

/-! ### Private helpers -/

/-- The value of a bit list, most significant first (copy of `UConst_hv`). -/
private def RConst_hv : List Bool → ℕ → ℕ
  | [], v => v
  | x :: bs, v => RConst_hv bs (2 * v + if x then 1 else 0)

private theorem RConst_hv_append (L1 L2 : List Bool) (v : ℕ) :
    RConst_hv (L1 ++ L2) v = RConst_hv L2 (RConst_hv L1 v) := by
  induction L1 generalizing v with
  | nil => rfl
  | cons x L ih => simp [RConst_hv, ih]

private theorem RConst_bits (k : ℕ) :
    RConst_hv (Nat.bits k).reverse 0 = k ∧ (k ≠ 0 → ∃ t, (Nat.bits k).reverse = true :: t) := by
  induction k using Nat.binaryRec' with
  | zero => simp [RConst_hv]
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.reverse_cons, RConst_hv_append, ih.1]
    refine ⟨?_, fun hk => ?_⟩
    · cases b <;> simp [RConst_hv, Nat.bit_val]
    · by_cases hn : n = 0
      · subst hn; simp [hb rfl]
      · obtain ⟨t, ht⟩ := ih.2 hn
        exact ⟨t ++ [b], by simp [ht]⟩

/-- Horner invariant: if `r` holds `v` and `r + 1` holds `1`, then after `rHorner r bs` the
register `r` holds `RConst_hv bs v` and `r + 1` still holds `1`. -/
private theorem RConst_horner_run (r : ℕ) : ∀ (bs : List Bool) (regs : ℕ → R) (v : ℕ),
    regs r = (v : R) → regs (r + 1) = 1 →
    rrunFrom env regs (rHorner (Q := Q) r bs) r = ((RConst_hv bs v : ℕ) : R) ∧
      rrunFrom env regs (rHorner (Q := Q) r bs) (r + 1) = 1
  | [], regs, v, h0, h1 => by
    simp [rHorner, RConst_hv, h0, h1]
  | false :: bs, regs, v, h0, h1 => by
    have hne : r + 1 ≠ r := by omega
    have hs1 : rstep env regs (RInstr.add r r r) r = ((2 * v : ℕ) : R) := by
      show Function.update regs r (regs r + regs r) r = _
      rw [Function.update_self, h0]
      push_cast; ring
    have hs2 : rstep env regs (RInstr.add r r r) (r + 1) = 1 := by
      rw [rstep_of_ne env regs (RInstr.add r r r) (r + 1) (by show r ≠ r + 1; omega)]
      exact h1
    have key := RConst_horner_run r bs (rstep env regs (RInstr.add r r r)) (2 * v) hs1 hs2
    have e : rHorner (Q := Q) r (false :: bs) = RInstr.add r r r :: rHorner r bs := by
      simp [rHorner]
    have hv' : RConst_hv (false :: bs) v = RConst_hv bs (2 * v) := by
      simp [RConst_hv]
    rw [e, rrunFrom_cons, hv']
    exact key
  | true :: bs, regs, v, h0, h1 => by
    have hne : r + 1 ≠ r := by omega
    have hs1 : rstep env regs (RInstr.add r r r) r = ((2 * v : ℕ) : R) := by
      show Function.update regs r (regs r + regs r) r = _
      rw [Function.update_self, h0]
      push_cast; ring
    have hs2 : rstep env regs (RInstr.add r r r) (r + 1) = 1 := by
      rw [rstep_of_ne env regs (RInstr.add r r r) (r + 1) (by show r ≠ r + 1; omega)]
      exact h1
    have hs3 : rstep env (rstep env regs (RInstr.add r r r)) (RInstr.add r r (r + 1)) r
        = ((2 * v + 1 : ℕ) : R) := by
      show Function.update (rstep env regs (RInstr.add r r r)) r
        (rstep env regs (RInstr.add r r r) r + rstep env regs (RInstr.add r r r) (r + 1)) r = _
      rw [Function.update_self, hs1, hs2]
      push_cast; ring
    have hs4 : rstep env (rstep env regs (RInstr.add r r r)) (RInstr.add r r (r + 1)) (r + 1)
        = 1 := by
      rw [rstep_of_ne env _ (RInstr.add r r (r + 1)) (r + 1) (by show r ≠ r + 1; omega)]
      exact hs2
    have key := RConst_horner_run r bs
      (rstep env (rstep env regs (RInstr.add r r r)) (RInstr.add r r (r + 1))) (2 * v + 1) hs3 hs4
    have e : rHorner (Q := Q) r (true :: bs) =
        RInstr.add r r r :: RInstr.add r r (r + 1) :: rHorner r bs := by
      simp [rHorner]
    have hv' : RConst_hv (true :: bs) v = RConst_hv bs (2 * v + 1) := by
      simp [RConst_hv]
    rw [e, rrunFrom_cons, rrunFrom_cons, hv']
    exact key

/-- The natural number `k` into register `r`, from any registers. -/
private theorem RConst_nat_run (k r : ℕ) (regs : ℕ → R) :
    rrunFrom env regs (rNat (Q := Q) k r) r = (k : R) := by
  unfold rNat
  split_ifs with hk
  · subst hk
    simp [rrunFrom_cons, rstep]
  · obtain ⟨t, ht⟩ := (RConst_bits k).2 hk
    have hv := (RConst_bits k).1
    rw [ht] at hv
    have h2 : RConst_hv t 1 = k := by simpa [RConst_hv] using hv
    have hX0 : rstep env (rstep env regs (RInstr.one r)) (RInstr.one (r + 1)) r = ((1 : ℕ) : R) := by
      rw [rstep_of_ne env _ (RInstr.one (r + 1)) r (by show r + 1 ≠ r; omega)]
      show Function.update regs r 1 r = ((1 : ℕ) : R)
      simp
    have hX1 : rstep env (rstep env regs (RInstr.one r)) (RInstr.one (r + 1)) (r + 1) = 1 := by
      show Function.update _ (r + 1) 1 (r + 1) = 1
      simp
    rw [ht, List.tail_cons, rrunFrom_cons, rrunFrom_cons]
    rw [(RConst_horner_run env r t _ 1 hX0 hX1).1, h2]

/-! ### Structure of the instructions -/

private theorem RConst_horner_form (r : ℕ) : ∀ (bs : List Bool) (ins : RInstr Q),
    ins ∈ rHorner (Q := Q) r bs → ins = RInstr.add r r r ∨ ins = RInstr.add r r (r + 1)
  | [], ins, h => by simp [rHorner] at h
  | false :: bs, ins, h => by
    simp [rHorner] at h
    rcases h with h | h
    · simp [h]
    · exact RConst_horner_form r bs ins h
  | true :: bs, ins, h => by
    simp [rHorner] at h
    rcases h with h | h | h
    · simp [h]
    · simp [h]
    · exact RConst_horner_form r bs ins h

private theorem RConst_nat_form (k r : ℕ) : ∀ ins ∈ rNat (Q := Q) k r,
    ins = RInstr.zero r ∨ ins = RInstr.one r ∨ ins = RInstr.one (r + 1) ∨
      ins = RInstr.add r r r ∨ ins = RInstr.add r r (r + 1) := by
  intro ins h
  unfold rNat at h
  split_ifs at h with hk
  · simp at h
    simp [h]
  · simp only [List.mem_cons] at h
    rcases h with h | h | h
    · simp [h]
    · simp [h]
    · rcases RConst_horner_form r _ ins h with h | h <;> simp [h]

private theorem RConst_form (z : ℤ) (r : ℕ) : ∀ ins ∈ rConst (Q := Q) z r,
    ins = RInstr.zero r ∨ ins = RInstr.one r ∨ ins = RInstr.one (r + 1) ∨
      ins = RInstr.add r r r ∨ ins = RInstr.add r r (r + 1) ∨ ins = RInstr.neg r r := by
  intro ins h
  unfold rConst at h
  split_ifs at h with hz
  · rcases RConst_nat_form (Q := Q) _ _ ins h with h | h | h | h | h <;> simp [h]
  · simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · rcases RConst_nat_form (Q := Q) _ _ ins h with h | h | h | h | h <;> simp [h]
    · simp [h]

/-! ### Length -/

private theorem RConst_horner_length (r : ℕ) : ∀ (bs : List Bool),
    (rHorner (Q := Q) r bs).length = bs.length + bs.count true
  | [] => by simp [rHorner]
  | x :: bs => by
    cases x <;> simp [rHorner, RConst_horner_length r bs] <;> omega

private theorem RConst_hs_length {O : Type} (one : ℕ) : ∀ (bs : List Bool) (cur b : ℕ),
    (hornerSteps (O := O) one bs cur b).length = bs.length + bs.count true
  | [], _, _ => by simp [hornerSteps]
  | true :: bs, cur, b => by
    simp [hornerSteps, RConst_hs_length one bs]; omega
  | false :: bs, cur, b => by
    simp [hornerSteps, RConst_hs_length one bs]; omega

private theorem RConst_nat_length {O : Type} (k r : ℕ) :
    (rNat (Q := Q) k r).length ≤ (emitNat (O := O) k 0).length + 1 := by
  unfold rNat emitNat
  split_ifs with hk
  · simp
  · simp only [List.length_cons, RConst_horner_length, RConst_hs_length]
    omega

private theorem RConst_emitNat_pos {O : Type} (k b : ℕ) :
    0 < (emitNat (O := O) k b).length := by
  unfold emitNat
  split_ifs <;> simp

/-! ### Main statements -/

/-- The constant `z` ends in register `r`, from any registers. -/
theorem rConst_run (regs : ℕ → R) (z : ℤ) (r : ℕ) :
    rrunFrom env regs (rConst z r) r = (z : R) := by
  unfold rConst
  split_ifs with hz
  · rw [RConst_nat_run, ← Int.cast_natCast, Int.toNat_of_nonneg hz]
  · rw [rrunFrom_append, rrunFrom_cons, rrunFrom_nil]
    simp only [rstep, Function.update_self]
    rw [RConst_nat_run]
    have h : z = -((z.natAbs : ℕ) : ℤ) := by omega
    rw [← Int.cast_natCast, ← Int.cast_neg, ← h]

/-- Every instruction writes `r` or `r + 1`. -/
theorem rConst_dest (z : ℤ) (r : ℕ) :
    ∀ ins ∈ (rConst (Q := Q) z r), ins.dest = r ∨ ins.dest = r + 1 := by
  intro ins h
  rcases RConst_form (Q := Q) z r ins h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [RInstr.dest]

/-- Every instruction names only `r` and `r + 1`. -/
theorem rConst_regs (z : ℤ) (r : ℕ) :
    ∀ ins ∈ (rConst (Q := Q) z r), ∀ i ∈ ins.regs, r ≤ i ∧ i ≤ r + 1 := by
  intro ins h i hi
  rcases RConst_form (Q := Q) z r ins h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [RInstr.regs] at hi <;> omega

/-- At most twice the length of the straight-line constant. -/
theorem rConst_length_le {O : Type} (z : ℤ) (r : ℕ) :
    (rConst (Q := Q) z r).length ≤ 2 * (emitConst (O := O) z 0).length := by
  have h1 := RConst_nat_length (Q := Q) (O := O) z.toNat r
  have h2 := RConst_nat_length (Q := Q) (O := O) z.natAbs r
  have h3 := RConst_emitNat_pos (O := O) z.toNat 0
  have h4 := RConst_emitNat_pos (O := O) z.natAbs 0
  unfold rConst emitConst
  split_ifs with hz
  · omega
  · simp only [List.length_append, List.length_singleton]
    omega

end RingCSP.Space
