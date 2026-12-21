module

public import RingCSP.Value.VDefs
public import RingCSP.Unif.UKParse
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

private theorem SlpRun_getD (N : ℕ) (regs : List (ZMod (2 ^ N))) (i : ℕ) :
    (regs.map ZMod.val).getD i 0 = (regs.getD i 0).val := by
  rw [show (0 : ℕ) = ZMod.val (0 : ZMod (2 ^ N)) from ZMod.val_zero.symm, List.getD_map]

private theorem SlpRun_exec (p : VPrep) (regs : List (ZMod (2 ^ p.N))) (i : OInstr UO) :
    execV p.N p.K p.dom p.R (regs.map ZMod.val) (onats i) = (ostep (vEnv p) regs i).val := by
  cases i with
  | zero => simp [execV, onats, ostep]
  | one =>
    have : ((1 : ZMod (2 ^ p.N))).val = 1 % 2 ^ p.N := by
      rw [← Nat.cast_one, ZMod.val_natCast]
    simp [execV, onats, ostep, this]
  | neg a =>
    have hl := ZMod.val_lt (regs.getD a 0)
    have e : (2 ^ p.N - (regs.getD a 0).val % 2 ^ p.N) % 2 ^ p.N = (-(regs.getD a 0)).val := by
      rw [ZMod.neg_val, Nat.mod_eq_of_lt hl]
      split_ifs with h
      · rw [h, ZMod.val_zero, Nat.sub_zero, Nat.mod_self]
      · have : (regs.getD a 0).val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
        rw [Nat.mod_eq_of_lt (by omega)]
    simp only [execV, onats, ostep, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      SlpRun_getD]
    simpa using e
  | add a b =>
    simp only [execV, onats, ostep, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      SlpRun_getD, ZMod.val_add]
    simp
  | mul a b =>
    simp only [execV, onats, ostep, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      SlpRun_getD, ZMod.val_mul]
    simp
  | eval q =>
    have hq : oracleV p.N p.K p.dom p.R q < 2 ^ p.N := by
      unfold oracleV; split_ifs with h
      · exact Nat.pow_lt_pow_right (by norm_num) h
      · exact Nat.two_pow_pos _
    simp only [execV, onats, ostep, vEnv, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      ZMod.val_natCast, Nat.mod_eq_of_lt hq]
    simp

private theorem SlpRun_foldl_len {N : ℕ} (env : UO → ZMod (2 ^ N)) (L : List (OInstr UO)) :
    ∀ regs : List (ZMod (2 ^ N)),
      (L.foldl (fun regs ins => regs ++ [ostep env regs ins]) regs).length
        = regs.length + L.length := by
  induction L with
  | nil => intro regs; simp
  | cons i L ih => intro regs; simp only [List.foldl_cons, ih, List.length_append,
      List.length_cons, List.length_nil]; omega

private theorem SlpRun_orun_len {N : ℕ} (env : UO → ZMod (2 ^ N)) (L : List (OInstr UO)) :
    (orun env L).length = L.length := by
  unfold orun; rw [SlpRun_foldl_len]; simp

private theorem SlpRun_orun_snoc {N : ℕ} (env : UO → ZMod (2 ^ N)) (L : List (OInstr UO)) (i : OInstr UO) :
    orun env (L ++ [i]) = orun env L ++ [ostep env (orun env L) i] := by
  simp [orun, List.foldl_append]

/-- The state after `n` steps. -/
private def SlpRun_st (p : VPrep) (P : List (OInstr UO)) (n : ℕ) : SlpState :=
  (List.replicate (min n p.N) (), p.N, p.K, p.h', p.dom, p.R, (P.drop (n - p.N)).map onats,
    (orun (vEnv p) (P.take (n - p.N))).map ZMod.val)

private theorem SlpRun_next (p : VPrep) (P : List (OInstr UO)) (n : ℕ) :
    Stepped.next slpM (SlpRun_st p P n) = SlpRun_st p P (n + 1) := by
  unfold Stepped.next
  rcases lt_or_ge n p.N with h | h
  · have ho : slpM.out (SlpRun_st p P n) = none := by
      change slpOut _ = _; unfold slpOut SlpRun_st; rw [if_neg]; simp only [List.length_replicate]; omega
    rw [ho]
    change slpStep _ = _
    unfold slpStep SlpRun_st
    rw [if_pos (by simp only [List.length_replicate]; omega)]
    have e1 : n - p.N = 0 := by omega
    have e2 : n + 1 - p.N = 0 := by omega
    have e3 : min (n + 1) p.N = min n p.N + 1 := by omega
    rw [e1, e2, e3, List.replicate_succ]
  · rcases lt_or_ge (n - p.N) P.length with hj | hj
    · have hd : P.drop (n - p.N) = P[n - p.N] :: P.drop (n - p.N + 1) := List.drop_eq_getElem_cons hj
      have ho : slpM.out (SlpRun_st p P n) = none := by
        change slpOut _ = _; unfold slpOut SlpRun_st; rw [if_neg]; simp only [hd]; simp; intro; omega
      rw [ho]
      change slpStep _ = _
      unfold slpStep SlpRun_st
      rw [if_neg (by simp only [List.length_replicate]; omega)]
      simp only [hd, List.map_cons]
      have e1 : n + 1 - p.N = n - p.N + 1 := by omega
      have e3 : min (n + 1) p.N = p.N := by omega
      have e4 : min n p.N = p.N := by omega
      rw [e1, e3, e4, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
        SlpRun_orun_snoc, List.map_append, List.map_singleton,
        List.length_replicate, Nat.min_self, SlpRun_exec]
    · have ho : slpM.out (SlpRun_st p P n) = some (decide (p.K * p.h' <
          Nat.size (((orun (vEnv p) (P.take (n - p.N))).map ZMod.val).getLastD 0))) := by
        change slpOut _ = _; unfold slpOut SlpRun_st; rw [if_pos]; simp [List.drop_eq_nil_of_le hj]; omega
      rw [ho]
      unfold SlpRun_st
      have e1 : min (n + 1) p.N = min n p.N := by omega
      rw [e1, List.drop_eq_nil_of_le hj, List.drop_eq_nil_of_le (by omega : P.length ≤ n + 1 - p.N),
        List.take_of_length_le hj, List.take_of_length_le (by omega : P.length ≤ n + 1 - p.N)]

private theorem SlpRun_run (p : VPrep) (S : Shape) (P : List (OInstr UO))
    (hS : sdata S = p.sd) (hP : ∀ i ∈ P, LeafOK S i) (n : ℕ) :
    slpM.run (p, encNats (P.flatMap onats)) n = SlpRun_st p P n := by
  induction n with
  | zero =>
    change slpInit _ = _
    unfold slpInit SlpRun_st
    simp only [RingCSP.Group3.decNats_encNats, ← hS, parseInstrs_onats S P hP]
    simp [orun]
  | succ n ih =>
    unfold Stepped.run at *
    rw [Function.iterate_succ_apply', ih, SlpRun_next]

private theorem SlpRun_out (p : VPrep) (P : List (OInstr UO)) :
    slpM.out (SlpRun_st p P (p.N + P.length)) =
      some (decide (p.K * p.h' < Nat.size ((orun (vEnv p) P).getLastD 0).val)) := by
  change slpOut _ = _
  unfold slpOut SlpRun_st
  have e : p.N + P.length - p.N = P.length := by omega
  rw [if_pos (by simp [e])]
  rw [e, List.take_length, show (0 : ℕ) = ZMod.val (0 : ZMod (2 ^ p.N)) from ZMod.val_zero.symm,
    List.getLastD_map]

private theorem SlpRun_size_nats (l : List ℕ) : size l ≤ 2 * (encNats l).length + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : (encNat x).length = 2 * Nat.size x + 1 := by
      simp [encNat, Nat.size_eq_bits_len]; ring
    simp only [size_list, List.map_cons, List.sum_cons, size_nat] at ih ⊢
    simp only [encNats, List.flatMap_cons, List.length_append] at ih ⊢
    rw [hx]; omega

private theorem SlpRun_size_instrs (P : List (OInstr UO)) :
    size (P.map onats) ≤ 2 * (encNats (P.flatMap onats)).length + 2 * P.length + 1 := by
  induction P with
  | nil => simp
  | cons i P ih =>
    have hi := SlpRun_size_nats (onats i)
    simp only [size_list, List.map_cons, List.sum_cons] at ih hi ⊢
    simp only [List.flatMap_cons, encNats, List.flatMap_append, List.length_append,
      List.length_cons] at ih hi ⊢
    omega

private theorem SlpRun_size_regs {N : ℕ} (L : List (ZMod (2 ^ N))) :
    size (L.map ZMod.val) ≤ L.length * (N + 2) + 1 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx : Nat.size x.val ≤ N := Nat.size_le.mpr (ZMod.val_lt x)
    simp only [size_list, List.map_cons, List.sum_cons, size_nat, List.length_cons] at ih ⊢
    nlinarith

private theorem SlpRun_size_drop (L : List (List ℕ)) (j : ℕ) : size (L.drop j) ≤ size L := by
  rw [size_list, size_list, List.map_drop]
  have := List.sum_take_add_sum_drop (L.map fun x => size x + 1) j
  omega

private theorem SlpRun_size_pad (k : ℕ) : size (List.replicate k ()) = 2 * k + 1 := by
  simp [size_list, List.map_replicate, List.sum_replicate]; ring

private theorem SlpRun_size_st (p : VPrep) (P : List (OInstr UO)) (n : ℕ) :
    size (SlpRun_st p P n) ≤ 8 * (size p + (encNats (P.flatMap onats)).length + P.length + p.N + 1) ^ 2 := by
  have h1 := SlpRun_size_pad (min n p.N)
  have h2 := SlpRun_size_drop (P.map onats) (n - p.N)
  have h3 := SlpRun_size_instrs P
  have h4 := SlpRun_size_regs (orun (vEnv p) (P.take (n - p.N)))
  have h5 : (orun (vEnv p) (P.take (n - p.N))).length ≤ P.length := by
    rw [SlpRun_orun_len, List.length_take]; omega
  have hp : size p.N + size p.K + size p.h' + size p.dom + size p.R ≤ size p := by
    simp only [VPrep.N, VPrep.K, VPrep.h', VPrep.dom, VPrep.R, size_prod]; omega
  have hm : min n p.N ≤ p.N := min_le_right _ _
  have hs : size (SlpRun_st p P n) = size (List.replicate (min n p.N) ()) + size p.N + size p.K +
      size p.h' + size p.dom + size p.R + size ((P.drop (n - p.N)).map onats) +
      size ((orun (vEnv p) (P.take (n - p.N))).map ZMod.val) := by
    simp only [SlpRun_st, size_prod]; omega
  rw [hs, List.map_drop]
  have h6 : (orun (vEnv p) (P.take (n - p.N))).length * (p.N + 2) ≤ P.length * (p.N + 2) :=
    Nat.mul_le_mul_right _ h5
  set X := size p + (encNats (P.flatMap onats)).length + P.length + p.N + 1 with hX
  have hPN : P.length * p.N ≤ X ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hXX : X ≤ X ^ 2 := by rw [sq]; exact Nat.le_mul_self X
  have h7 : P.length * (p.N + 2) = P.length * p.N + 2 * P.length := by ring
  omega

/-- **V09.** The interpreter grows the pad (`N` steps), runs the program (`|P|` steps) and
answers `K h' < size Z` for the last register `Z`. -/
theorem slpM_runs : ∃ a : ℕ, ∀ (p : VPrep) (S : Shape) (P : List (OInstr UO)),
    sdata S = p.sd → (∀ i ∈ P, LeafOK S i) →
    slpM.Runs (p, encNats (P.flatMap onats)) (p.N + P.length)
      (a * (size p + (encNats (P.flatMap onats)).length + P.length + p.N + 1) ^ 2)
      (decide (p.K * p.h' < Nat.size ((orun (vEnv p) P).getLastD 0).val)) := by
  refine ⟨8, fun p S P hS hP => Stepped.runs_of_run ?_ fun n => ?_⟩
  · rw [SlpRun_run p S P hS hP, SlpRun_out]
  · rw [SlpRun_run p S P hS hP]; exact SlpRun_size_st p P n

end RingCSP.Value
